# Exact dictionary retrieval development result

On 526 real Aspell misspellings and a 234,454-term normalized dictionary, every tested arm returned the same original lexicographic answer set at each radius. The shared suffix verifier used approximately 10.24 MB of logical index and output payload at radius two. It recorded a median of 220 µs and a p95 of 378 µs, above the proposed 100/180 µs thresholds. An ordinary exact verifier using the same short-prefix buckets had a faster median. A fixed-prefix ordinary control improved to 154/283 µs. The larger conventional deletion index remained fastest at radius two.

Receipts and source are archived for reproducibility. The separate held-out streams remained sealed. The source dictionary and query corpus are not redistributed here.

The measured sources were the installed Webster dictionary and the `aspell.dat` development list published by Roger Mitton. Use an equivalent retained dictionary and the original development input, then run `cargo run --locked --release -- PATH_TO_WORDS PATH_TO_ASPELL`. The benchmark reports actual output equality and timings. Compare the checked-in JSON for the reported development host. [Corpus source](https://titan.dcs.bbk.ac.uk/~roger/corpora.html)
