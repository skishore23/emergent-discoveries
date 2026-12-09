//! Exact original edit-distance filter using the conventional Symmetric Delete idea.

use rapidfuzz::distance::levenshtein;

const PREFIX: usize = 7;

fn key(word: &[u8], omit1: usize, omit2: usize) -> u64 {
    word.iter()
        .enumerate()
        .filter(|(i, _)| *i != omit1 && *i != omit2)
        .fold(1, |code, (_, b)| code * 27 + u64::from(b - b'a' + 1))
}

pub(crate) fn keys(word: &[u8], radius: usize, output: &mut Vec<u64>) {
    output.clear();
    let prefix = &word[..word.len().min(PREFIX)];
    output.push(key(prefix, PREFIX, PREFIX));
    for i in 0..prefix.len() {
        output.push(key(prefix, i, PREFIX));
        if radius >= 2 {
            for j in i + 1..prefix.len() {
                output.push(key(prefix, i, j));
            }
        }
    }
    output.sort_unstable();
    output.dedup();
}

/// If two full words are within d edits, their respective first p symbols
/// have a common subsequence after at most d deletions on each side.
pub struct Index {
    entries: Vec<(u64, u32)>,
    radius: usize,
}

impl Index {
    pub fn new(dictionary: &[String], radius: usize) -> Self {
        let (mut entries, mut scratch) = (Vec::new(), Vec::new());
        for (i, word) in dictionary.iter().enumerate() {
            keys(word.as_bytes(), radius, &mut scratch);
            let id = u32::try_from(i).expect("dictionary index");
            entries.extend(scratch.iter().map(|k| (*k, id)));
        }
        entries.sort_unstable();
        Self { entries, radius }
    }

    pub fn payload_bytes(&self) -> usize {
        self.entries.len() * std::mem::size_of::<(u64, u32)>()
    }

    pub fn search(&self, dictionary: &[String], query: &str) -> Vec<Vec<u8>> {
        let mut query_keys = Vec::new();
        keys(query.as_bytes(), self.radius, &mut query_keys);
        let mut candidates = Vec::new();
        for code in query_keys {
            let first = self.entries.partition_point(|&(k, _)| k < code);
            let last = self.entries.partition_point(|&(k, _)| k <= code);
            candidates.extend(self.entries[first..last].iter().map(|&(_, id)| id));
        }
        candidates.sort_unstable();
        candidates.dedup();
        let distance = levenshtein::BatchComparator::new(query.bytes());
        let config = levenshtein::Args::default()
            .score_cutoff(self.radius)
            .score_hint(self.radius);
        candidates
            .iter()
            .filter_map(|&id| {
                let word = &dictionary[id as usize];
                if word.len().abs_diff(query.len()) <= self.radius
                    && distance.distance_with_args(word.bytes(), &config).is_some()
                {
                    Some(word.as_bytes().to_vec())
                } else {
                    None
                }
            })
            .collect()
    }
}
