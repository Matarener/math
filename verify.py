"""Run all finite checks or the checks for a single paper."""
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SUITES = {
    "streaming-membership": ["check.py", "sizes.py", "prior.py"],
    "mcsp-width": ["check.py", "check_segments.py", "check_rectangles.py", "check_schedule.py"],
    "randomized-mcsp": ["check_xor.py", "verify.py", "check_spectrum.py"],
}


def main():
    if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
        raise SystemExit("Enable Python assertions to run these checks.")
    for name in sys.argv[1:] or SUITES:
        if name not in SUITES:
            raise SystemExit("Choose from " + ", ".join(SUITES))
        for script in SUITES[name]:
            print(f"\n== {name}/tests/{script} ==", flush=True)
            subprocess.run([sys.executable, "-B", script], cwd=HERE / name / "tests",
                           check=True, env=dict(os.environ, PYTHONHASHSEED="0"))
    print("\nAll selected finite checks passed.")


if __name__ == "__main__":
    main()
