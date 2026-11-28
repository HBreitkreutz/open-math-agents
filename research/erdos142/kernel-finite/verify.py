"""Regenerate and kernel-check a finite transversal proof in a pinned Mathlib environment."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from emit import emit

HERE = Path(__file__).resolve().parent

def verify(prime, build_dir, lean):
    trace = HERE / f"p{prime}.lrat.xz"
    if not trace.is_file():
        raise SystemExit(f"This checkout does not contain a trace for p={prime}.")
    build_dir.mkdir(parents=True, exist_ok=True)
    emit(prime, trace, build_dir, 400_000)
    modules = (build_dir / "modules.txt").read_text(encoding="ascii").splitlines()
    for prefix in ("Model", "Result"):
        name = f"{prefix}{prime}"
        shutil.copyfile(HERE / f"{name}.lean", build_dir / f"{name}.lean")
        modules.append(name)
    env = os.environ.copy()
    paths = [str(build_dir.resolve())]
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    for step, module in enumerate(modules, 1):
        print(f"[{step}/{len(modules)}] {module}", flush=True)
        subprocess.run([lean, "-j", "1", "-o", module + ".olean", module + ".lean"],
                       cwd=build_dir, env=env, check=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int)
    parser.add_argument("--work", type=Path, help="Directory for the generated modules and compiled proofs.")
    parser.add_argument("--lean", default=shutil.which("lean"), help="Path to the pinned lean executable.")
    args = parser.parse_args()
    if not args.lean:
        parser.error("Provide --lean or run inside the pinned lake environment.")
    lean_path = str(Path(args.lean).absolute())
    if args.work:
        verify(args.prime, args.work.resolve(), lean_path)
    else:
        with tempfile.TemporaryDirectory(prefix=f"mixed-{args.prime}-") as folder:
            verify(args.prime, Path(folder), lean_path)
