"""Compile reviewed claims and keep the public claim text tied to the Lean source."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


FORMAL = Path(__file__).resolve().parent
ROOT = FORMAL.parent
ARCHIVE_BASE = "d7dc22b64ec2fbaa844f0e0ec96d55e67af97d0f"
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")
SPEC_MARKER = "<!-- BEGIN LEAN CLAIM -->"
SPEC_END = "<!-- END LEAN CLAIM -->"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.run(
        ["git", *args], cwd=ROOT, capture_output=True, check=False
    )


def path_in_repo(value, pattern):
    require(re.fullmatch(pattern, value), f"unexpected repository path {value!r}")
    path = ROOT / value
    require(path.is_file() and path.resolve() == path, f"expected a tracked file at {value}")
    return path


def body_without_claim(content):
    if SPEC_MARKER in content or SPEC_END in content:
        require(content.count(SPEC_MARKER) == content.count(SPEC_END) == 1, "invalid Lean claim markers")
        before, claim = content.split(SPEC_MARKER)
        require(SPEC_END in claim, "Lean claim markers are out of order")
        content = before + claim.split(SPEC_END, 1)[1].removeprefix("\n")
    return content.rstrip() + "\n\n"


def render_or_check(path, expected, render):
    if render:
        path.write_text(expected, encoding="utf-8")
    else:
        require(
            path.is_file() and path.read_text(encoding="utf-8") == expected,
            f"{path.relative_to(ROOT)} differs from the reviewed source. Run formal/check.py --render.",
        )


def review_claim(claim, render):
    for key in ("theorem", "statement"):
        require(LEAN_NAME.fullmatch(claim[key]), f"invalid Lean name {claim[key]!r}")
    lean_path = r"formal/Publication/[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*\.lean"
    spec = path_in_repo(claim["spec"], lean_path)
    proof = path_in_repo(claim["proof"], lean_path)
    support = [path_in_repo(path, lean_path) for path in claim.get("support", [])]
    study = path_in_repo(claim["study"], r"studies/[a-z0-9-]+/README\.md")
    review = json.loads(path_in_repo(claim["review"], r"formal/reviews/[a-z0-9-]+\.json").read_bytes())
    require(spec != proof, "statement and proof need separate modules")
    for key in ("proposer", "statement_reviewer", "final_reviewer", "scope", "significance"):
        require(isinstance(review.get(key), str) and review[key].strip(), f"missing review field {key}")
    require(
        review["proposer"] not in (review["statement_reviewer"], review["final_reviewer"]),
        "the proposer cannot approve the statement or its publication",
    )
    require(review.get("decision") == "APPROVED", "missing independent publication approval")
    require(review.get("claim") == claim, "the review must name the exact claim title, files and Lean declarations")

    spec_bytes = spec.read_bytes()
    proof_bytes = proof.read_bytes()
    body = body_without_claim(study.read_text(encoding="utf-8"))
    for name, data in (("spec", spec_bytes), ("proof", proof_bytes), ("readme", body.encode())):
        require(review.get(f"{name}_sha256") == digest(data), f"review does not cover current {name}")
    require(
        review.get("support_sha256", {}) == {
            path.relative_to(ROOT).as_posix(): digest(path.read_bytes()) for path in support
        },
        "review does not cover current supporting proof modules",
    )

    commit = review["approved_statement_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "pin the approved statement commit")
    require(git("merge-base", "--is-ancestor", commit, "HEAD").returncode == 0, "statement approval must precede publication")
    old_spec = git("show", f"{commit}:{claim['spec']}")
    require(old_spec.returncode == 0 and old_spec.stdout == spec_bytes, "the approved statement was changed")
    for path in [proof, *support]:
        require(
            git("cat-file", "-e", f"{commit}:{path.relative_to(ROOT).as_posix()}").returncode != 0,
            "proof was already present at statement approval",
        )
    require(not re.search(rb"(?m)^\s*(?:public\s+)?import\s+Publication\b", spec_bytes), "keep the approved statement and its local definitions together")

    title = claim["title"]
    require(title.strip() and len(title.splitlines()) == 1, "use a single-line claim title")
    claim_block = (
        f"{SPEC_MARKER}\n\n## Lean-checked claim\n\n```lean\n"
        f"{spec_bytes.decode().rstrip()}\n```\n\n"
        f"[Independent scope and significance review](../../{claim['review']})\n\n{SPEC_END}\n"
    )
    render_or_check(study, body + claim_block, render)
    proof_module = ".".join(proof.relative_to(FORMAL).with_suffix("").parts)
    spec_module = ".".join(spec.relative_to(FORMAL).with_suffix("").parts)
    return title, claim["study"], proof_module, spec_module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render", action="store_true", help="refresh generated claims and imports")
    args = parser.parse_args()
    claims = json.loads((FORMAL / "claims.json").read_bytes())
    require(isinstance(claims, list), "claims.json must contain a list")
    sources = [
        "import Publication.OrbitRegression",
        "import Publication.LatinSpec",
        "import Publication.RingSpec",
    ]
    index = [
        "# Lean-checked claims",
        "",
        "This list is generated from the [publication manifest](claims.json). "
        "The archived notes and inputs live in the [research archive](../archive/README.md).",
        "",
    ]
    names = set()
    study_paths = set()
    original_tree = git("ls-tree", "-r", "--name-only", ARCHIVE_BASE, "--", "studies")
    require(original_tree.returncode == 0, "the checkout must include the original public archive commit")
    archived = {
        path for path in original_tree.stdout.decode().splitlines()
        if re.fullmatch(r"studies/[a-z0-9-]+/README\.md", path)
    }
    for claim in claims:
        require(claim["theorem"] not in names and claim["study"] not in study_paths, "duplicate claim")
        names.add(claim["theorem"])
        study_paths.add(claim["study"])
        title, study, proof, spec = review_claim(claim, args.render)
        sources.extend((f"import {spec}", f"import {proof}"))
        index.append(f"- [{title}](../{study}#lean-checked-claim)")
    if not claims:
        index.append("No research result has passed the Lean publication gate yet.")
    for study in ROOT.glob("studies/*/README.md"):
        name = study.relative_to(ROOT).as_posix()
        published = name in study_paths
        has_claim = SPEC_MARKER in study.read_text(encoding="utf-8")
        require(published or name in archived, f"{name} needs publication approval. Use conjectures/ for drafts.")
        require(not has_claim or published, f"unregistered formal claim in {study}")
    for draft in ROOT.glob("conjectures/*/README.md"):
        require(
            draft.read_text(encoding="utf-8").startswith("# Conjecture: "),
            f"label {draft.relative_to(ROOT)} as a conjecture",
        )
    sources.append("")
    sources.extend(
        f"#publication_check {claim['theorem']} : {claim['statement']}" for claim in claims
    )
    render_or_check(FORMAL / "Publication.lean", "\n".join(sources).rstrip() + "\n", args.render)
    render_or_check(FORMAL / "README.md", "\n".join(index) + "\n", args.render)
    version = subprocess.check_output(["lake", "env", "lean", "--short-version"], cwd=FORMAL, text=True).strip()
    require((FORMAL / "lean-toolchain").read_text().strip() == f"leanprover/lean4:v{version}", "the active Lean toolchain does not match the pin")
    subprocess.run(["lake", "build"], cwd=FORMAL, check=True)


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"Publication blocked. {error}") from error
