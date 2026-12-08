#!/bin/sh
set -eu
cd "$(CDPATH='' cd "$(dirname "$0")" && pwd)"
python_bin=$(printenv C7_REPLAY_PYTHON || printf python3)
"$python_bin" -B work/native-07.py
"$python_bin" -B audit/check-family.py benchmark work/polynomial-06.json work/arithmetic-04.py
