# Modular affine continuations

Run the frozen reference with Homebrew Python 3.13 and no third-party dependencies.

```sh
/opt/homebrew/bin/python3.13 affine_continuation.py solve < case.json
/opt/homebrew/bin/python3.13 affine_continuation.py verify < replay.json
/opt/homebrew/bin/python3.13 affine_continuation.py control < case.json
/opt/homebrew/bin/python3.13 affine_continuation.py profile < case.json
```

The case has integer `n,m,k,p,b`, an ordered `records` array, and a `requests` array. A record has a unique nonempty string `id` and `equations`. An equation is `[mask,rhs]`, with a nonnegative integer coefficient mask of at most n bits, and rhs either 0 or 1. Bit 0 is the first native variable. A request has `withdrawn` (original IDs), `common` (equations), and `continuation` (equations). For instance:

```json
{"n":2,"m":2,"k":1,"p":3,"b":1,
 "records":[{"id":"first","equations":[[1,0]]},{"id":"second","equations":[[1,0]]}],
 "requests":[{"withdrawn":["first"],"common":[],"continuation":[]}]}
```

The solver returns `layers` of disjoint original IDs and `answers` in request order. An answer is null or has `id`, native `point` mask and kernel `basis` masks. The example returns ID `second`, point 0 and basis `[2]`. The replay JSON is `{"case": <case>, "result": <solver output>}`. Invalid input exits 2 with a JSON error on stderr.

For a long-lived catalogue, import `parse_case` and `compile_catalogue` from `affine_continuation`. Compile once, validate each new request with `case.request(data)`, and call `prepared.answer(request)`. Request withdrawals are per snapshot and count against the original catalogue budget. Full independent replay intentionally reconstructs preprocessing and does not inherit the solver's warm state.

The mathematical statement and scope are in [proof-01.md](proof-01.md). Development checks can be run with `/opt/homebrew/bin/python3.13 development_01.py`.
