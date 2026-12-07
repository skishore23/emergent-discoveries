# Exact witness capacity of Latin squares

The order-16 table `bose-sixteen` has 256 records `(row, column, symbol)`. An exclusion query accepts a record when all three labels differ. Each record goes to its first accepting query. Both solver and verifier receive the same original table. The solver seeks the longest ordered list in which every query gets an original record. The verifier checks each assignment in menu order. [Table and cases](data/complete-cases.json)

The original solver detects that two left translations of the normalized table give different results in opposite orders, 15 and 8, at label 4. After relabeling a column, that supplies the noncommuting pair needed for an eight-query construction. The solver lifts all eight queries back to the input labels. Its last query uses a fresh ID on each axis and receives `(4,1,11)`. Each of the seven earlier queries rejects that record. Exact replay counts `211, 39, 1, 1, 1, 1, 1, 1` assigned records. The general rank ceiling makes eight optimal. [Original menus and replay](data/complete-scores.json)

## Complete Latin squares

**Review status.** This archived proof and solver cover order six and above. The statement under Lean review asks for the classification from order three. Its small-order coverage and general proof must both pass before promotion.

For an explicit Latin square of order at least six, the capacity is **seven exactly when the square is isotopic to an abelian group table**, and eight otherwise. An isotopy independently relabels each of the three axes. The exact solver normalizes the table, tests its translations, and uses Latin division to recover an optimal menu in deterministic quadratic time and space in the table order. [Proof](LATIN-PROOF.md) · [Solver](latin_capacity.py)

The group-table theorem supplies the seven ceiling on the abelian branch. Its proof transports the equality pattern of seven tail witnesses to a cyclic or elementary abelian reference group, where a scalar identity reduces the rank bound from eight to seven. For explicit group tables, capacity is one at order one, four at order two, seven for abelian groups of order at least three, and eight for nonabelian groups. [Group-table proof](GROUP-PROOF.md) · [Group-table solver](group_capacity.py)

## At most one table order of erased cells

For order n at least six and at most n erasures, capacity remains seven or eight. In the archived order-six example `exact-trade-6-hide`, erasing the four traded cells changes the optimum from eight to seven. The algorithm checks only the surviving cells as potential native witnesses. [Masked cases](data/masked-cases.json.gz)

Two possible prefix queries with distinct labels on every axis determine six intersections between their different-axis lines. Capacity eight holds exactly when all six intersections are distinct surviving cells and **exactly two of the three opposite free-label pairs agree**. The accepted construction restores the prefix and six tail witnesses. That yields a general quartic algorithm. The solver has a quadratic path for the subclass admitting a same-order abelian completion, which always has capacity seven. Both the ordinary full-memory run and the Emergent run with the archive erased found the criterion independently. [Criterion and proof](MASK-PROOF.md) · [Executable masked solver](masked_capacity.py)

## What the five-arm comparison showed

Three independently launched blocks each contained five matched research runs. The arms were an ordinary full-memory model, a ranked iterative control, Emergent with the archive erased, full Emergent, and the ordinary model with the same theorem bundle. Every run scored 16 of 16 on the common frozen masked cases. The 240 exact answers contained 1,770 original witnesses. The research cutoffs were enforced and all scoring used the submissions present at cutoff. The ranked iterative arm met its registered fidelity checks. The equal coverage supplies no measured advantage from theorem access or from the Emergent procedure on this workload. [Five-arm scores](data/five-arm-summary.json)

The complete-square result separately passed 13 independently selected cases and 100 native witnesses, including independent exhaustive search for three order-six inputs. The sparse-case replay can recheck the frozen outputs with the executable from the archive-erasure arm and a separate exact search at order six. The replay does not rerun model research. The result concerns these explicit input families. External priority and runtime advantage over the strongest alternative construction remain open.

## Reproduce

From the repository root, using Python 3.10 or later.

```sh
cd studies/latin-witness-capacity
python3 -B complete_replay.py verify data/complete-cases.json python3 -B latin_capacity.py
python3 -B masked_replay.py
```

The dimension-three ceiling is an instance of the skew Hamming set-pair bound. Group verification and partial Latin embeddings supply related algebraic controls and context. The exact witness menus and the criterion for their survival are the results of this study. [Skew Hamming bound](https://arxiv.org/abs/2607.17261) · [Constructive group verification](https://eccc.weizmann.ac.il/report/2023/195/) · [Latin trades and group embeddings](https://users.monash.edu.au/~iwanless/papers/groupembedJAC.pdf)
