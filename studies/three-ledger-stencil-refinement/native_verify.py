"""Original-object checks. No compiler, anchor, solver, or elimination dependency."""
AXES = ("rows", "columns", "bins")


def validate_source(stencil, max_cells=1024):
    if set(stencil) != {*AXES, "cells"}:
        raise ValueError("stencil keys must be rows, columns, bins, cells")
    cells = stencil["cells"]
    if not isinstance(cells, dict) or len(cells) > max_cells:
        raise ValueError("invalid cells")
    if any(not isinstance(cell, str) or not cell for cell in cells):
        raise ValueError("invalid cell name")
    for axis in AXES:
        if not isinstance(stencil[axis], dict) or len(stencil[axis]) > max_cells:
            raise ValueError("invalid ledger")
        if any(
            not isinstance(label, str) or not label or type(quota) is not int
            or not 0 <= quota <= max_cells
            for label, quota in stencil[axis].items()
        ):
            raise ValueError("invalid ledger entry")
    for labels in cells.values():
        if not isinstance(labels, (list, tuple)) or len(labels) != 3:
            raise ValueError("each cell requires three labels")
        if any(not isinstance(label, str) or label not in stencil[axis]
               for axis, label in zip(AXES, labels)):
            raise ValueError("cell uses undeclared ledger label")


def replay(stencil, q, counts, axes=AXES, intervals=None):
    validate_source(stencil)
    if type(q) is not int or not 0 < q or q.bit_length() > 128:
        raise ValueError("invalid scale")
    if set(counts) != set(stencil["cells"]):
        raise ValueError("missing or extra cell counts")
    if intervals is not None and set(intervals) != set(counts):
        raise ValueError("missing or extra intervals")
    totals = {axis: dict.fromkeys(stencil[axis], 0) for axis in axes}
    for cell, count in counts.items():
        if type(count) is not int or not 0 <= count <= q:
            raise ValueError(f"out-of-range count: {cell}")
        if intervals is not None:
            start, end = intervals[cell]
            if any(type(bound) is not int for bound in (start, end)):
                raise ValueError(f"nonintegral layer endpoint: {cell}")
            if not 0 <= start <= end <= q or end - start != count:
                raise ValueError(f"invalid layer interval: {cell}")
        for axis in axes:
            label = stencil["cells"][cell][AXES.index(axis)]
            totals[axis][label] += count
    for axis in axes:
        if totals[axis] != {label: q * quota for label, quota in stencil[axis].items()}:
            raise ValueError(f"wrong original totals for {axis}")
    return True

