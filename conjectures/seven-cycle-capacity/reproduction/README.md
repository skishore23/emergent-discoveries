# Reproduce the 700-coordinate seven-cycle certificate

In the [worked exchange](../README.md#worked-exchange), the desired new word conflicts with two old words. A second new word can replace the other blocker, and the two insertions separate. Repeating this exchange in 65,022,604,413,264 compatible contexts preserves the 45-coordinate side-book size. The complete construction gives the strict lower endpoint **3.258840745092116107389603946877**. [Manuscript](MANUSCRIPT.md)

## Run the checks

Use Python 3.10 or newer on a POSIX system. No third-party Python packages are needed. Run the following from this directory.

```sh
python3 -B retrieve_upstream.py
sh replay.sh
```

The first command retrieves six data files from one immutable LaVerdi commit and checks every SHA-256 digest. The second command runs offline. It verifies the input manifest, five-coordinate factors and original product rows, the guarded exchange, all 44 consuming branches, and separation within and among 22,001 terminal rectangles. It checks an explicit 700-residue member and rejects five corrupted constructions. A separate audit recomputes the projected blockers and exact recurrence, and compares the unrounded integers. A clean run on macOS took about 12 seconds and used under 90 MB peak resident memory, excluding retrieval. Keep Python assertions enabled.

The [exact certificate](work/family-certificate-07.json) contains the complete integer cardinalities and their differences as decimal strings. The [family specification](work/family-candidate-06.json) describes the replacement map. Its status field records the earlier development stage. The exact executable comparison establishes that the modified cardinality exceeds LaVerdi’s pinned cardinality at dimension 700. The [public bounds ledger](https://teorth.github.io/optimizationproblems/constants/9a.html) records the comparison source.

This release is an exact computational certificate. The [Lean arithmetic replay](audit/ArithmeticReplay.lean) checks integer comparisons and the root bracket. The [full Lean statement](../Spec.lean) awaits its independence proof. Outside reproduction and human peer review are pending.

## Data and attribution

The [upstream source manifest](upstream-sources.json) supplies immutable URLs and digests. The archive supplies retrieval instructions for third-party data. The [MIT license](LICENSE) covers the included Emergent files. The manuscript identifies the source of the recursive layout, earlier product methods, and the mixed-port separation rules. [Manuscript and references](MANUSCRIPT.md#attribution)
