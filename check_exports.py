"""Check an already built project with the export tools in its Lean toolchain.

Run from the project root using "lake env python3 check_exports.py".
This script does not install dependencies, contact a registry or build
untrusted code in isolation. Use only with trusted source and build files.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def run(*args, **kwargs):
    return subprocess.run([str(a) for a in args], check=True, **kwargs)


def output(*args):
    return run(*args, stdout=subprocess.PIPE).stdout.decode("utf-8").strip()


def check(directory, all_kernels):
    config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
    target = "RankOne.Submission.theorem_1_1"
    supplemental = "RankOne.model_iff_orbit"
    axioms = ["propext", "Quot.sound", "Classical.choice"]
    if (config["theorem_names"] != [target] or config["definition_names"]
            or config["permitted_axioms"] != axioms
            or config["challenge_module"] != "Palomar.Challenge"
            or config["solution_module"] != "Palomar.Solution"):
        raise ValueError("Unexpected comparator configuration")

    prefix = Path(output("lean", "--print-prefix"))
    ext = ".exe" if sys.platform == "win32" else ""

    def tool(name):
        path = prefix / "bin" / (name + ext)
        if not path.is_file():
            raise FileNotFoundError(path)
        return path

    lake_libs = [prefix / "bin/libLake_shared.dll",
                 prefix / "lib/lean/libLake_shared.so",
                 prefix / "lib/lean/libLake_shared.dylib"]
    lib = next((p for p in lake_libs if p.is_file()), None)
    compare = [tool("lean"), "-DwarningAsError=true"]
    if lib is not None:
        compare.append("--load-dynlib=" + str(lib))
    compare.extend(["--run", "ExportCheck.lean"])
    targets = output(*compare, "targets").split()
    if not all(name in targets for name in [target, *axioms]):
        raise ValueError("Missing advertised target or axiom")

    def export(which, extra=()):
        dest = directory / (which + ".ndjson")
        module = config[which + "_module"]
        print("Exporting", module, flush=True)
        with dest.open("wb") as stream:
            run(tool("leanexport"), module, "--", *targets, *extra, stdout=stream)
        with dest.open("rb") as stream:
            if "meta" not in json.loads(stream.readline()):
                raise ValueError("Invalid Lean export header")
            stream.seek(0)
            digest = hashlib.sha256()
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(block)
        print(which, dest.stat().st_size, "bytes, SHA-256", digest.hexdigest(), flush=True)
        return dest

    challenge = export("challenge")
    solution = export("solution", [supplemental])
    run(*compare, challenge, solution)
    settings = {
        "use_stdin": False, "export_file_path": str(solution),
        "permitted_axioms": axioms, "unpermitted_axiom_hard_error": True,
        "num_threads": 3, "nat_extension": True, "string_extension": True,
    }
    nano = directory / "nanoda.json"
    nano.write_text(json.dumps(settings), encoding="utf-8")
    kernels = [
        ("leanchecker", "--from-export", solution),
        ("nanoda_bin", nano),
        ("con-ron", "--verified", solution),
    ]
    if all_kernels:
        kernels.extend([
            ("leanchecker-paranoid", "--from-export", solution),
            ("con-leche", "--verified", solution),
            ("lean4lean", "--import", solution),
        ])
    for name, *args in kernels:
        print("Checking with", name, flush=True)
        run(tool(name), *args)
        print(name, "accepted the export", flush=True)
    print("Local export checks passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true",
                        help="also run the other three bundled checkers")
    args = parser.parse_args()
    if not Path(".lake/build").is_dir():
        raise SystemExit("Build Palomar.Solution and Palomar.Challenge first.")
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    with tempfile.TemporaryDirectory(dir=Path(".lake").resolve()) as directory:
        check(Path(directory), args.all)


if __name__ == "__main__":
    main()
