# JSON CLI

Run `/opt/homebrew/bin/python3.13 dispatch.py < request.json`. Python 3.10 or later with the standard library is sufficient.

The input has `vertices` (count), `arcs` (ordered records `[tail,head,mark1,mark2]`), and optionally `instance` (an object with vectors `lower`, `upper`, `balance`, `quota`, and `cost`). Vertex indices are zero-based. Net inflow is positive. A loop has zero net inflow. Bounds may be negative for signed adjustments. Marks are integer 0 or 1 and overlap is allowed. Costs are integers or quoted integers or fractions such as `"-2/3"`; a denominator must be positive.

Success emits `status: "ok"`, joint `D`, `individual_D` in counter order, and `obstructions`. There is one witness for each distinct nontrivial support exponent. A witness has original arc-index `support`, `cycles` (lists of `[arc,sign]`), `scores` in cycle order with two entries each, `determinant` (null for one cycle), and `exponent`. For the individually safe branch where D=2 the exponent-two witness has determinant +2 or -2.

If an instance was supplied, `optimization` has `original` and `refined`, each null for infeasibility or an object with `flow` (whole units in original arc order) and `cost` (canonical rational string in original price units). Divide the refined vector by D to obtain original-scale quantities. The `relaxed_optimum` is the exact refined cost or null.

Invalid input or a refused computation returns status `invalid` or `refused` with a reason and exit code 2. Success exits 0. Limits are 65,536 input bytes, 32 vertices, 16 arcs, 128 bits per integer, 150,000 active-bound combinations and 200,000 native free-coordinate assignments. The latter limit applies only if the LP-selected vector is fractional. The structural scan has at most 65,535 supports and applies even on a particular instance with zero-capacity arcs because D describes the graph across all boxes.
