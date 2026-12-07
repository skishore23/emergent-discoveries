# Publishing a Lean-checked claim

The [formal catalog](README.md) is generated. The [exploratory archive](../archive/README.md) retains the earlier notes and computational results, including corrections. Put new unproved work under `conjectures/<name>/README.md`, headed `# Conjecture: …`, with its assumptions and the tests it actually passes.

1. Write the smallest readable standalone Lean specification. Include the original data, legal moves or queries, objective and quantifiers. Give it a closed `def statement : Prop`. Include a hand-worked example and an edge case that would change the result if a hypothesis were weakened.
2. An independent reviewer compares definitions and scope with the original problem. Commit the spec before adding its proof. The reviewed commit and identical spec bytes are required by the publication check.
3. Prove exactly `theorem result : Name.statement` in a separate module. Run the pinned toolchain with warnings as errors. The gate checks the compiled theorem's declared type by exact name and lists its transitive axioms. The only permitted axioms are Lean's standard `propext`, `Quot.sound` and `Classical.choice`. The Linux CI also replays exported declarations in a separate kernel process.
4. After the build, a reviewer other than the proposer checks for weakened hypotheses, disguised assumptions, and discrepancies between the formal definitions and the complete public text. Record why the result warrants release, its closest known alternative, and the scope of any computational checks. This review is a separate judgment about meaning and significance. The kernel supplies the proof check.
5. Add a claim record to `claims.json` and its review under `reviews/`. The manifest entry has `title`, `study`, `spec`, `statement`, `proof`, `theorem` and `review`. The review repeats this exact entry as `claim` and records `decision: "APPROVED"`, `proposer`, `statement_reviewer`, `final_reviewer`, `scope`, `significance`, `approved_statement_commit`, and SHA-256 digests of the spec, proof and accompanying README as `spec_sha256`, `proof_sha256` and `readme_sha256`. For the README digest, remove the generated claim block if present and normalize trailing whitespace to two newlines.
6. If the proof imports supporting modules from this repository, list their paths in the claim's `support` field and record their hashes by path in the review's `support_sha256` field.
7. Run `python3 -B formal/check.py --render` from a full Git checkout with Elan installed. This inserts the exact Lean specification into the study README and refreshes the formal catalog and build imports. CI checks these files without rewriting them. A manual sentence cannot replace or expand a generated claim without re-review.

The repository's publication check verifies the recorded gate inputs and the proof. Any change to a reviewed statement, proof or accompanying public text invalidates the recorded approval. Use a new review after any such change. The statement and reviewer judgment remain inspectable in Git history.

The binary transport regression proves that a valid four-slot wiring can violate the archived universal period-two sentence. The guard tests also try a weaker theorem, a custom axiom and a placeholder proof.

```sh
python3 -B formal/check.py
python3 -B formal/check_regressions.py
```
