"""Run the finite QGT examples and compare their output with the recorded results."""
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CASES = (
    ("verify.py", "checks.txt"),
    ("growing_lists.py", "growing_lists.txt"),
    ("quadruples.py", "quadruples.txt"),
    ("check_orientation.py", "orientation-checks.txt"),
    ("check_restricted_columns.py", "restricted-columns-checks.txt"),
    ("check_exterior.py", "exterior-checks.txt"),
    ("check_allocation.py", "allocation-checks.txt"),
    ("check_samples.py", "sample-checks.txt"),
    ("check_cycle_feedback.py", "cycle-feedback-checks.txt"),
)


def main():
    for program, record in CASES:
        result = subprocess.run(
            [sys.executable, "-I", "-X", "utf8", str(ROOT / program)],
            stdout=subprocess.PIPE, text=True, encoding="utf-8", check=True,
        )
        expected = (ROOT / record).read_text(encoding="utf-8-sig").splitlines()
        actual = result.stdout.splitlines()
        if expected != actual:
            for line in unified_diff(expected, actual, record, program, lineterm=""):
                print(line)
            raise SystemExit(f"Unexpected output from {program}")
        print(f"Matched {record}", flush=True)
    print(f"All {len(CASES)} finite checks matched their records.")


if __name__ == "__main__":
    main()
