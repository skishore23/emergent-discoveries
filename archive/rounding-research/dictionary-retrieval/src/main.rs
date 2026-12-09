mod bucket;
mod deletion;

use fst::{IntoStreamer, Set};
use levenshtein_automata::LevenshteinAutomatonBuilder;
use rapidfuzz::distance::levenshtein;
use std::collections::BTreeSet;
use std::error::Error;
use std::io::Write;
use std::time::{Duration, Instant};

fn normalized(path: &str, aspell: bool) -> Result<Vec<String>, Box<dyn Error>> {
    let content = std::fs::read_to_string(path)?;
    Ok(content
        .lines()
        .filter(|line| !aspell || !line.starts_with('$'))
        .filter(|line| !line.is_empty() && line.bytes().all(|b| b.is_ascii_alphabetic()))
        .map(str::to_ascii_lowercase)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect())
}

fn reference(query: &[u8], word: &[u8]) -> usize {
    let mut prior = (0..=query.len()).collect::<Vec<_>>();
    let mut current = vec![0; query.len() + 1];
    for (i, a) in word.iter().enumerate() {
        current[0] = i + 1;
        for (j, b) in query.iter().enumerate() {
            current[j + 1] = (prior[j] + usize::from(a != b))
                .min(current[j] + 1)
                .min(prior[j + 1] + 1);
        }
        std::mem::swap(&mut current, &mut prior);
    }
    prior[query.len()]
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().collect();
    let lexicon = normalized(&args[1], false)?;
    let queries = normalized(&args[2], true)?;
    let index_begin = Instant::now();
    let set = Set::from_iter(lexicon.iter())?;
    let index_elapsed = index_begin.elapsed();
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    writeln!(
        out,
        "# lexicon\t{}\tqueries\t{}\tindex_bytes\t{}\tindex_ns\t{}",
        lexicon.len(),
        queries.len(),
        set.as_fst().as_bytes().len(),
        index_elapsed.as_nanos()
    )?;
    writeln!(out,"pass\tradius\tquery\tcount\toutput_bytes\tscan_ns\tparametric_factory_ns\tparametric_dfa_ns\tparametric_enum_ns\tfst_dfa_ns\tfst_enum_ns\tdeletion_ns\tbucket_scan_ns\tbucket_share_ns\tbucket_fixed_scan_ns\tbucket_fixed_share_ns")?;
    for radius in [1, 2] {
        let begin = Instant::now();
        let factory = LevenshteinAutomatonBuilder::new(radius as u8, false);
        let factory_ns = begin.elapsed().as_nanos();
        let start = Instant::now();
        let delete_index = deletion::Index::new(&lexicon, radius);
        writeln!(
            out,
            "# deletion\tradius\t{radius}\tbytes\t{}\tbuild_ns\t{}",
            delete_index.payload_bytes(),
            start.elapsed().as_nanos()
        )?;
        let start = Instant::now();
        let buckets = bucket::Index::new(&lexicon, radius);
        writeln!(
            out,
            "# bucket\tradius\t{radius}\tbytes\t{}\tbuild_ns\t{}\tgroups\t{}",
            buckets.payload_bytes(&lexicon),
            start.elapsed().as_nanos(),
            buckets.entries()
        )?;
        for pass in 0..3 {
            for (i, q) in queries.iter().enumerate() {
                let scan = || {
                    let start = Instant::now();
                    let comparator = levenshtein::BatchComparator::new(q.bytes());
                    let config = levenshtein::Args::default()
                        .score_cutoff(radius)
                        .score_hint(radius);
                    let expected = lexicon
                        .iter()
                        .filter(|x| {
                            x.len().abs_diff(q.len()) <= radius
                                && comparator.distance_with_args(x.bytes(), &config).is_some()
                        })
                        .map(|x| x.as_bytes().to_vec())
                        .collect::<Vec<_>>();
                    (expected, start.elapsed())
                };
                let params = || -> Result<(Vec<Vec<u8>>, Duration, Duration), Box<dyn Error>> {
                    let start = Instant::now();
                    let dfa = factory.build_dfa(q);
                    let dfa_elapsed = start.elapsed();
                    let start = Instant::now();
                    let found = set.search(&dfa).into_stream().into_bytes();
                    Ok((found, dfa_elapsed, start.elapsed()))
                };
                let raw = || -> Result<(Vec<Vec<u8>>, Duration, Duration), Box<dyn Error>> {
                    let start = Instant::now();
                    let lev = fst::automaton::Levenshtein::new(q, radius as u32)?;
                    let dfa_elapsed = start.elapsed();
                    let start = Instant::now();
                    let found = set.search(lev).into_stream().into_bytes();
                    Ok((found, dfa_elapsed, start.elapsed()))
                };
                let ((expected, scan_time), (parametric, pd, pe), (fst, fd, fe)) = match pass {
                    0 => (scan(), params()?, raw()?),
                    1 => {
                        let a = params()?;
                        let b = raw()?;
                        (scan(), a, b)
                    }
                    _ => {
                        let b = raw()?;
                        let a = scan();
                        (a, params()?, b)
                    }
                };
                let evaluate_bucket = |shared, fixed| {
                    let start = Instant::now();
                    let hits = buckets.search(&lexicon, q, shared, fixed);
                    (hits, start.elapsed())
                };
                let (bucket_scan, bucket_share) = if pass % 2 == 0 {
                    (evaluate_bucket(false, false), evaluate_bucket(true, false))
                } else {
                    let shared = evaluate_bucket(true, false);
                    (evaluate_bucket(false, false), shared)
                };
                assert_eq!(
                    bucket_scan.0, expected,
                    "bucket scan mismatch: {q}, {radius}"
                );
                assert_eq!(
                    bucket_share.0, expected,
                    "bucket suffix mismatch: {q}, {radius}"
                );
                let (fixed_scan, fixed_share) = if pass % 2 == 0 {
                    (evaluate_bucket(false, true), evaluate_bucket(true, true))
                } else {
                    let shared = evaluate_bucket(true, true);
                    (evaluate_bucket(false, true), shared)
                };
                assert_eq!(
                    fixed_scan.0, expected,
                    "fixed bucket mismatch: {q}, {radius}"
                );
                assert_eq!(
                    fixed_share.0, expected,
                    "fixed suffix mismatch: {q}, {radius}"
                );
                let start = Instant::now();
                let deleted = delete_index.search(&lexicon, q);
                let delete_time = start.elapsed();
                assert_eq!(deleted, expected, "deletion index mismatch: {q}, {radius}");
                assert_eq!(
                    parametric, expected,
                    "parametric DFA mismatch: {q}, {radius}"
                );
                assert_eq!(fst, expected, "FST per-query DFA mismatch: {q}, {radius}");
                if pass == 0 && i < 24 {
                    let audit = lexicon
                        .iter()
                        .filter(|x| {
                            x.len().abs_diff(q.len()) <= radius
                                && reference(q.as_bytes(), x.as_bytes()) <= radius
                        })
                        .map(|x| x.as_bytes().to_vec())
                        .collect::<Vec<_>>();
                    assert_eq!(
                        audit, expected,
                        "native dynamic programming mismatch: {q}, {radius}"
                    );
                    if i == 0 {
                        let terms = expected
                            .iter()
                            .map(|x| std::str::from_utf8(x).unwrap())
                            .collect::<Vec<_>>();
                        writeln!(out, "# worked\t{q}\t{radius}\t{}", terms.join(" "))?;
                    }
                }
                writeln!(
                    out,
                    "{pass}\t{radius}\t{q}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    expected.len(),
                    expected.iter().map(|x| x.len()).sum::<usize>(),
                    scan_time.as_nanos(),
                    factory_ns,
                    pd.as_nanos(),
                    pe.as_nanos(),
                    fd.as_nanos(),
                    fe.as_nanos(),
                    delete_time.as_nanos(),
                    bucket_scan.1.as_nanos(),
                    bucket_share.1.as_nanos(),
                    fixed_scan.1.as_nanos(),
                    fixed_share.1.as_nanos()
                )?;
            }
        }
    }
    Ok(())
}
