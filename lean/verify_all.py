"""Audit saved QGT records or check the standalone files one at a time."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
RECORDS = ROOT / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def targets():
    """Read the selected declarations, grouped by standalone file."""
    groups = {}
    for line in (RECORDS / "targets.txt").read_text(encoding="utf-8").splitlines():
        stem, declaration = line.split()
        names = groups.setdefault(stem, [])
        if declaration in names:
            raise ValueError(f"Duplicate target {declaration} in {stem}")
        names.append(declaration)
    if not groups or set(groups) != {p.stem for p in LEAN.glob("*.lean")}:
        raise ValueError("Lean files and targets.txt disagree")
    return groups


def check_manifest(groups):
    """Check all listed files, including the inputs to the report audit."""
    seen = set()
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for line in lines:
        expected, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT) or path in seen or digest(path) != expected:
            raise ValueError(f"Invalid manifest entry or changed file {name}")
        seen.add(path)
    required = {RECORDS / "targets.txt"}
    for stem in groups:
        required.update({LEAN / f"{stem}.lean", RECORDS / f"{stem}.txt"})
    if not required <= seen:
        raise ValueError("Incomplete verification manifest")


def review(source, names, log):
    text = source.read_text(encoding="utf-8-sig")
    if re.search(r"\b(sorry|admit|unsafe|axiom|native_decide|sorryAx)\b", text):
        raise ValueError(f"Inspect source tokens in {source.name}")
    if re.search(r"(?i)\b(error|warning):|internal panic|sorryAx", log):
        raise ValueError(f"Inspect checker output for {source.name}")
    reports = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", log)
    if sorted(names) != sorted(name for name, _ in reports):
        raise ValueError(f"Missing or extra dependency report in {source.name}")
    for name, deps in reports:
        unexpected = {d.strip() for d in deps.split(",") if d.strip()} - ALLOWED
        if unexpected:
            raise ValueError(f"Unexpected dependencies for {name}: {unexpected}")
    return len(reports)


def run_lean(source, wasm):
    if wasm:
        cwd = source.parent
        cmd = ["node", str(wasm.resolve() / "check.mjs"), source.name,
               "--strict", "-D", "warningAsError=true"]
    else:
        # Lake resolves dependencies in the caller's Mathlib project.
        cwd = Path.cwd()
        cmd = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", str(source)]
    proc = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = proc.stdout.decode("utf-8", errors="replace")
    print(log, flush=True)
    proc.check_returncode()
    return log


def main():
    groups = targets()
    parser = argparse.ArgumentParser(description=__doc__)
    engine = parser.add_mutually_exclusive_group()
    engine.add_argument("--wasm", type=Path, help="folder containing check.mjs")
    engine.add_argument("--records", action="store_true", help="audit saved hashes and reports only")
    parser.add_argument("--only", choices=groups, help="select one standalone file")
    args = parser.parse_args()

    if args.records:
        check_manifest(groups)
    count = 0
    for stem, names in groups.items():
        if args.only and args.only != stem:
            continue
        source = LEAN / f"{stem}.lean"
        print(stem, digest(source), flush=True)
        if args.records:
            log = (RECORDS / f"{stem}.txt").read_text(encoding="utf-8-sig")
        else:
            log = run_lean(source, args.wasm)
        count += review(source, names, log)
    status = "Saved records verified." if args.records else "Lean checks passed."
    print(status, count, "reports.")


if __name__ == "__main__":
    main()
