"""Rebuild each local proof in a fresh directory with Lean and mathlib v4.16.0."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from graphlib import TopologicalSorter
from hashlib import sha256
from contextlib import nullcontext
import argparse

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--keep", type=Path, help="Create a new directory for the compiler outputs")
parser.add_argument("--jobs", type=int, default=3)
args = parser.parse_args()
sources = {f.stem: f.read_text(encoding="utf-8") for f in sorted(ROOT.glob("*.lean"))}
if not {"ReflectedWalk", "OMABridge", "OMAStatement"} <= sources.keys():
    raise SystemExit("Missing a required entry point")
graph = TopologicalSorter()
for name, source in sources.items():
    imports = re.findall(r"^import (\w+)", source, re.M)
    missing = set(imports) - set(sources) - {"Mathlib", "Std"}
    if missing:
        raise SystemExit(f"Missing imports for {name}: {missing}")
    graph.add(name, *(i for i in imports if i in sources))
graph.prepare()
LEAN = shutil.which("lean")
if not LEAN:
    raise SystemExit("Run with Lean 4.16.0 in the mathlib Lake environment.")
version = subprocess.check_output([LEAN, "--version"], cwd=ROOT, text=True).strip()
if "version 4.16.0," not in version:
    raise SystemExit(f"Expected Lean 4.16.0. Found {version}")
print(version, flush=True)
deps = []
for item in os.environ.get("LEAN_PATH", "").split(os.pathsep):
    if item:
        path = Path(item).resolve()
        if path != ROOT and ROOT / ".lake" / "build" / "lib" != path:
            deps.append(str(path))
if not deps:
    raise SystemExit("Use lake env python3 check.py with compiled mathlib dependencies.")


def check(name):
    src = name + ".lean"
    text = sources[name]
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text):
        raise SystemExit(f"Review required in {src}")
    (work / src).write_text(text, encoding="utf-8")
    result = subprocess.run([LEAN, "-j2", "-DwarningAsError=true", "-o", name + ".olean", src],
                            cwd=work, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = result.stdout
    if result.returncode:
        raise SystemExit(f"Failed {src}\n{log}")
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
    for report in reports:
        extra = set(map(str.strip, report.split(","))) - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise SystemExit(f"Unexpected axiom dependencies in {src} {extra}")
    num = len(reports) + log.count("does not depend on any axioms")
    if (not num and name != "Base4") or num != text.count("#print axioms "):
        raise SystemExit(f"Incomplete axiom report in {src}\n{log}")
    return src, num, sha256(text.encode()).hexdigest(), log


if args.keep:
    args.keep.mkdir()
with (nullcontext(args.keep) if args.keep else tempfile.TemporaryDirectory(prefix="walk-")) as folder:
    work = Path(folder).resolve()
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *deps]))
    modules = checked = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = {}
        while graph.is_active():
            for name in graph.get_ready():
                pending[pool.submit(check, name)] = name
            for job in wait(pending, return_when=FIRST_COMPLETED).done:
                src, num, digest, log = job.result()
                graph.done(pending.pop(job))
                checked += num
                modules += 1
                print(f"\n{src}  {digest}\n{log}", end="", flush=True)
    if (modules, checked) != (122, 505):
        raise SystemExit(f"Unexpected totals: {modules} modules, {checked} reports")
    print(f"\nPASS  {modules} modules, {checked} axiom reports")
