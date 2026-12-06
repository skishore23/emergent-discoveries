"""Retain a minimum-weight one-representative family of offsets per live state."""
from frontier import Frontier, advance, compile_pair, finish, initial


def two_offsets(frontier):
    by_live = {}
    for (live, offset), rank in frontier.rows.items():
        choices = by_live.setdefault(live, [])
        if len(choices) < 2:
            choices.append((rank, offset))
            choices.sort()
        elif (rank, offset) < choices[-1]:
            choices[-1] = rank, offset
            choices.sort()
    rows = {(live, offset): rank for live, choices in by_live.items()
            for rank, offset in choices}
    return Frontier(frontier.program, frontier.index, rows)


def advance_refined(program, frontier, stop, *, trace=None):
    if frontier.program is not program or not 0 <= frontier.index <= stop <= len(program.events):
        raise ValueError("invalid event seam")
    for end in range(frontier.index + 1, stop + 1):
        generated = advance(program, frontier, end)
        frontier = two_offsets(generated)
        if trace is not None:
            trace.append((len(program.events[end - 1].after), len(frontier.rows), len(generated.rows)))
    return frontier


def solve(case):
    program = compile_pair(case)
    return finish(program, advance_refined(program, initial(program), len(program.events)))
