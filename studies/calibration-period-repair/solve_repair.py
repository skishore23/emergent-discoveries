"""Complete answer to the native prescribed-order repair problem."""
import json
import sys
from calibration import solve as calibrate
from repair import replay, solve


def complete(channels, order):
    result = solve(channels, order)
    return finish(channels, order, result)


def finish(channels, order, result):
    repaired = replay(channels, order, result["swaps"])
    result["repaired_channel"] = repaired
    result["calibration"] = calibrate([channels[0], repaired])
    return result


if __name__ == "__main__":
    packet = json.load(sys.stdin)
    print(json.dumps(complete(packet["channels"], packet["order"])))
