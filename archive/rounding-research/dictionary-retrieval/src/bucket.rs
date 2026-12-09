//! Prefix buckets with exact deletion admission and banded suffix verification.

use crate::deletion::keys;
use rapidfuzz::distance::levenshtein;

const DEPTH: usize = 5;
const EMPTY: u8 = 3;

struct Bucket {
    begin: u32,
    end: u32,
    minimum: u16,
    maximum: u16,
}

pub struct Index {
    buckets: Vec<Bucket>,
    grouping: Vec<(u32, u32)>,
    short: Vec<u32>,
    radius: usize,
}

impl Index {
    pub fn new(dictionary: &[String], radius: usize) -> Self {
        let mut index = Self {
            buckets: Vec::new(),
            grouping: Vec::new(),
            short: Vec::new(),
            radius,
        };
        let mut current = 0;
        let mut scratch = Vec::new();
        while current < dictionary.len() {
            let word = dictionary[current].as_bytes();
            if word.len() < DEPTH {
                index.short.push(u32::try_from(current).expect("word id"));
                current += 1;
                continue;
            }
            let prefix = &word[..DEPTH];
            let end = current
                + dictionary[current..].partition_point(|w| w.as_bytes().starts_with(prefix));
            let mut lengths = dictionary[current..end].iter().map(String::len);
            let mut minimum = word.len();
            let mut maximum = word.len();
            for size in lengths.by_ref() {
                minimum = minimum.min(size);
                maximum = maximum.max(size);
            }
            let label = u32::try_from(index.buckets.len()).expect("bucket id");
            index.buckets.push(Bucket {
                begin: u32::try_from(current).expect("word id"),
                end: u32::try_from(end).expect("word endpoint"),
                minimum: u16::try_from(minimum).expect("word length"),
                maximum: u16::try_from(maximum).expect("word length"),
            });
            keys(prefix, radius, &mut scratch);
            index
                .grouping
                .extend(scratch.iter().map(|&k| (u32::try_from(k).unwrap(), label)));
            current = end;
        }
        index.grouping.sort_unstable();
        index
    }

    pub fn entries(&self) -> usize {
        self.buckets.len()
    }

    pub fn payload_bytes(&self, words: &[String]) -> usize {
        self.grouping.len() * std::mem::size_of::<(u32, u32)>()
            + self.buckets.len() * std::mem::size_of::<Bucket>()
            + self.short.len() * std::mem::size_of::<u32>()
            + words
                .iter()
                .map(|w| w.len() + std::mem::size_of::<u32>())
                .sum::<usize>()
            + std::mem::size_of::<u32>()
    }

    fn candidates(&self, query: &[u8], fixed_cut: bool) -> Vec<u32> {
        let mut labels = Vec::new();
        let mut scratch = Vec::new();
        let (lower_cut, upper_cut) = if fixed_cut {
            let one_cut = query.len().min(DEPTH);
            (one_cut, one_cut)
        } else {
            (DEPTH - self.radius, query.len().min(DEPTH + self.radius))
        };
        for prefix_len in lower_cut..=upper_cut {
            keys(&query[..prefix_len], self.radius, &mut scratch);
            for key in &scratch {
                let Ok(k) = u32::try_from(*key) else { continue };
                let lower = self.grouping.partition_point(|&(x, _)| x < k);
                let upper = self.grouping.partition_point(|&(x, _)| x <= k);
                labels.extend(self.grouping[lower..upper].iter().map(|&(_, label)| label));
            }
        }
        labels.sort_unstable();
        labels.dedup();
        labels.retain(|&label| {
            let bucket = &self.buckets[label as usize];
            query.len().saturating_sub(self.radius) <= bucket.maximum as usize
                && query.len() + self.radius >= bucket.minimum as usize
        });
        labels
    }

    pub fn search(
        &self,
        dictionary: &[String],
        query: &str,
        shared: bool,
        fixed_cut: bool,
    ) -> Vec<Vec<u8>> {
        let labels = self.candidates(query.as_bytes(), fixed_cut);
        let score = levenshtein::BatchComparator::new(query.bytes());
        let config = levenshtein::Args::default()
            .score_cutoff(self.radius)
            .score_hint(self.radius);
        let exact = |word: &str| {
            word.len().abs_diff(query.len()) <= self.radius
                && score.distance_with_args(word.bytes(), &config).is_some()
        };
        let mut hits = Vec::new();
        if query.len().saturating_sub(self.radius) < DEPTH {
            hits.extend(
                self.short
                    .iter()
                    .copied()
                    .filter(|&i| exact(&dictionary[i as usize])),
            );
        }
        for label in labels {
            let bucket = &self.buckets[label as usize];
            if shared {
                suffix_walk(dictionary, query.as_bytes(), bucket, self.radius, &mut hits);
            } else {
                hits.extend((bucket.begin..bucket.end).filter(|&i| exact(&dictionary[i as usize])));
            }
        }
        hits.sort_unstable();
        hits.iter()
            .map(|&i| dictionary[i as usize].as_bytes().to_vec())
            .collect()
    }
}

struct Row {
    left: usize,
    cells: [u8; 5],
}

impl Row {
    fn get(&self, j: usize) -> u8 {
        j.checked_sub(self.left)
            .and_then(|i| self.cells.get(i))
            .copied()
            .unwrap_or(EMPTY)
    }

    fn initial(query_len: usize, radius: usize) -> Self {
        let mut first = Self {
            left: 0,
            cells: [EMPTY; 5],
        };
        for j in 0..=radius.min(query_len) {
            first.cells[j] = j as u8;
        }
        first
    }

    fn advance(&self, query: &[u8], depth: usize, byte: u8, radius: usize) -> Self {
        let left = depth.saturating_sub(radius);
        let mut next = Self {
            left,
            cells: [EMPTY; 5],
        };
        for j in left..=query.len().min(depth + radius) {
            let from_previous_row = self.get(j) + 1;
            next.cells[j - left] = if j == 0 {
                from_previous_row.min(EMPTY)
            } else {
                from_previous_row
                    .min(next.get(j - 1) + 1)
                    .min(self.get(j - 1) + u8::from(byte != query[j - 1]))
                    .min(EMPTY)
            };
        }
        next
    }
}

fn suffix_walk(words: &[String], query: &[u8], range: &Bucket, radius: usize, hits: &mut Vec<u32>) {
    let mut rows = vec![Row::initial(query.len(), radius)];
    let mut previous: &[u8] = &[];
    let mut i = range.begin as usize;
    let end = range.end as usize;
    while i < end {
        let word = words[i].as_bytes();
        let shared = previous
            .iter()
            .zip(word)
            .take(rows.len() - 1)
            .take_while(|(a, b)| a == b)
            .count();
        rows.truncate(shared + 1);
        let mut pruned = false;
        for depth in shared..word.len() {
            let row = rows
                .last()
                .unwrap()
                .advance(query, depth + 1, word[depth], radius);
            if row.cells.iter().all(|&cost| cost > radius as u8) {
                let dead_prefix = &word[..depth + 1];
                i += words[i..end].partition_point(|w| w.as_bytes().starts_with(dead_prefix));
                pruned = true;
                break;
            }
            rows.push(row);
        }
        if !pruned {
            if rows.last().unwrap().get(query.len()) <= radius as u8 {
                hits.push(i as u32);
            }
            i += 1;
        }
        previous = word;
    }
}
