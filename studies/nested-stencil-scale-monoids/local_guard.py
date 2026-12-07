"""Bound a single local verification process on Darwin."""
from subprocess import Popen, run
import sys
from time import monotonic, sleep


if __name__ == "__main__":
    wall_limit, memory_limit_kib = 120, 512 * 1024
    start = monotonic()
    process = Popen(sys.argv[1:])
    try:
        while process.poll() is None:
            measure = run(["/bin/ps", "-o", "rss=", "-p", str(process.pid)],
                          capture_output=True, text=True)
            rss = measure.stdout.strip()
            if rss and int(rss) > memory_limit_kib:
                raise SystemExit(f"verification exceeded {memory_limit_kib} KiB RSS")
            if monotonic() - start > wall_limit:
                raise SystemExit(f"verification exceeded {wall_limit} seconds")
            sleep(0.1)
        raise SystemExit(process.returncode)
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
