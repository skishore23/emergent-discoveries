"""Confirm that the release guard rejects statement and proof substitutions."""

from pathlib import Path
import subprocess
import tempfile


FORMAL = Path(__file__).resolve().parent


cases = (
    (
        "exact",
        "def approved : Prop := 1 = 1\ntheorem result : approved := rfl",
        True,
        "Publication checked result",
    ),
    (
        "weakened",
        "def approved : Prop := 1 = 1\ntheorem result : True := trivial",
        False,
        "must state exactly approved",
    ),
    (
        "postulated",
        "def approved : Prop := 1 = 1\naxiom premise : approved\ntheorem result : approved := premise",
        False,
        "unapproved transitive axioms",
    ),
    (
        "placeholder",
        "def approved : Prop := 1 = 1\ntheorem result : approved := by sorry",
        False,
        "unapproved transitive axioms: [sorryAx]",
    ),
    (
        "trusted compiler shortcuts",
        "def approved : Prop := 1 = 1\ntheorem result : approved := by unfold approved; native_decide",
        False,
        "unapproved transitive axioms",
    ),
    (
        "false named period",
        "def approved : Prop := Publication.OrbitRegression.badUniversalClaim\n"
        "theorem result : Publication.OrbitRegression.counterexample := "
        "Publication.OrbitRegression.falseUniversal",
        False,
        "must state exactly approved",
    ),
)


def main():
    with tempfile.TemporaryDirectory() as directory:
        case_path = Path(directory) / "GateCase.lean"
        for name, declarations, expected_success, diagnostic in cases:
            case_path.write_text(
                "import Publication.OrbitRegression\n\n"
                + declarations
                + "\n\n#publication_check result : approved\n",
                encoding="utf-8",
            )
            result = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", str(case_path)],
                cwd=FORMAL, text=True, capture_output=True, check=False,
            )
            output = result.stdout + result.stderr
            if ((result.returncode == 0) != expected_success) or diagnostic not in output:
                raise SystemExit(f"Statement regression failed for {name}.\n{output}")
            print(f"Passed publication regression: {name}")


if __name__ == "__main__":
    main()
