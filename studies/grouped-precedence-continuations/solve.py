"""One exact solver process, including native expansion and witness generation."""
import json
import resource
import sys
from time import perf_counter

from model import expand
from verifier import oriented, order, verify_order


def main():
    resource.setrlimit(resource.RLIMIT_CPU, (19, 20))
    method = sys.argv[1]
    started = perf_counter()
    payload = json.load(sys.stdin)
    instance = expand(payload["instance"])
    if method == "candidate":
        from candidate import solve
        result = solve(instance)
    elif method == "order":
        setting = payload["setting"]
        if set(setting) != set(instance.baseline) or any(type(v) is not int or v not in (0, 1) for v in setting.values()):
            raise ValueError("invalid setting")
        edges = oriented(instance.records, setting)
        ordering = order(instance.vertices, edges)
        if ordering is not None:
            verify_order(instance.vertices, edges, ordering)
        result = {"order": ordering}
    else:
        from ordinary import ControlLimit, compiled_bdd, native_smt
        solver = {"z3": native_smt, "bdd": compiled_bdd}[method]
        try:
            result = solver(instance)
        except ControlLimit as exc:
            result = {"status": "unresolved", "reason": str(exc)}
    usage = resource.getrusage(resource.RUSAGE_SELF)
    rss = usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024
    print(json.dumps({"result": result, "elapsed": perf_counter() - started,
                      "cpu": usage.ru_utime + usage.ru_stime, "rss_bytes": rss}))


if __name__ == "__main__":
    main()
