"""Run one frozen evaluator with a CPU limit and sampled Darwin RSS."""
import resource
from subprocess import Popen, run
import sys
from time import monotonic, sleep


def cpu_limit():
    resource.setrlimit(resource.RLIMIT_CPU, (60, 60))


if __name__ == "__main__":
    start=monotonic()
    process=Popen(sys.argv[1:], preexec_fn=cpu_limit)
    try:
        while process.poll() is None:
            current=run(["/bin/ps","-o","rss=","-p",str(process.pid)],
                        capture_output=True,text=True).stdout.strip()
            if current and int(current)>256*1024:
                raise SystemExit("recorded RSS exceeded frozen 256 MiB ceiling")
            if monotonic()-start>60:
                raise SystemExit("wall time exceeded 60 seconds")
            sleep(0.1)
        raise SystemExit(process.returncode)
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
