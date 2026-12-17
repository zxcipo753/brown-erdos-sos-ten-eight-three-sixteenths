#!/usr/bin/env python3
"""Audit the BESPi8 Lean 4 source and replay closed proof terms in independent kernels."""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "BESPi8"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"(?:\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b|set_option\s+linter\.)"
)
PRINT = re.compile(r"^#print axioms ([.\w]+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
KERNEL_REPORTS = {
    "leanchecker": ROOT / "leanchecker_report.txt",
    "leanchecker-paranoid": ROOT / "leanchecker_paranoid_report.txt",
}
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

HEADLINES = 17
MAIN_TARGETS = [
    "BESPi8.minkowski_sum_avoids_eight",
    "BESPi8.two_phase_partition_exists",
    "BESPi8.global_preservation_r8",
    "BESPi8.phase2_no_third_shared_vertex",
    "BESPi8.cert_weight_bounds_valid",
    "BESPi8.cert_all_pair_multisets_valid",
    "BESPi8.cert_d144_pair_multisets_valid",
    "BESPi8.cert_all_5683_C1_valid",
    "BESPi8.cert_all_294_C2_valid",
    "BESPi8.cert_all_C2_valid",
    "BESPi8.two_phase_weighting_inequality",
    "BESPi8.bes_pi8_upper_bound_from_C1",
    "BESPi8.bes_pi8_catalogue_coverage",
    "BESPi8.bes_pi8_finite_upper_bound",
    "BESPi8.bes_pi8_asymptotic_upper_bound",
    "BESPi8.bes_pi8_limit_of_lower_bound",
    "BESPi8.one_weight_lp_dual_barrier",
    "BESPi8.Audit.spec_gate_minkowski_sum_avoids_eight",
    "BESPi8.Audit.spec_gate_two_phase_partition_exists",
    "BESPi8.Audit.spec_gate_global_preservation_r8",
    "BESPi8.Audit.spec_gate_phase2_no_third_shared_vertex",
    "BESPi8.Audit.spec_gate_cert_weight_bounds_valid",
    "BESPi8.Audit.spec_gate_cert_all_pair_multisets_valid",
    "BESPi8.Audit.spec_gate_cert_d144_pair_multisets_valid",
    "BESPi8.Audit.spec_gate_cert_all_5683_C1_valid",
    "BESPi8.Audit.spec_gate_cert_all_294_C2_valid",
    "BESPi8.Audit.spec_gate_cert_all_C2_valid",
    "BESPi8.Audit.spec_gate_two_phase_weighting_inequality",
    "BESPi8.Audit.spec_gate_bes_pi8_upper_bound_from_C1",
    "BESPi8.Audit.spec_gate_bes_pi8_catalogue_coverage",
    "BESPi8.Audit.spec_gate_bes_pi8_finite_upper_bound",
    "BESPi8.Audit.spec_gate_bes_pi8_asymptotic_upper_bound",
    "BESPi8.Audit.spec_gate_bes_pi8_limit_of_lower_bound",
    "BESPi8.Audit.spec_gate_one_weight_lp_dual_barrier",
    "BESPi8.Audit.verified_bundle",
    "BESPi8.catalogue_example",
    "BESPi8.phase_one_unique",
    "BESPi8.pair_computation",
    "BESPi8.catalogue_sound",
    "BESPi8.c2_sound",
    "BESPi8.c2_covered",
    "BESPi8.participants_checked",
    "BESPi8.computed_eq",
    "BESPi8.free_sound",
    "BESPi8.tree_sound",
    "BESPi8.c1_internal_closed",
    "BESPi8.c1_orb_closed",
    "BESPi8.c1_ext_all_compat",
    "BESPi8.orbTreeOf_valid",
    "BESPi8.two_graph_density_bound",
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        input=stdin,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def source_audit():
    files = sorted(
        p
        for p in ROOT.rglob("*.lean")
        if not {".lake", ".git", "_refs"}.intersection(p.relative_to(ROOT).parts)
    )
    require(files, "No .lean files found")
    counts, digests, findings = {}, {}, []
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        counts[name] = len(lines)
        digests[name] = sha256(path)
        for number, line in enumerate(lines, 1):
            code_part = line.split("--", 1)[0]
            if FORBIDDEN.search(code_part):
                findings.append(f"{name}:{number}: {line.strip()}")
    require(not findings, "\n".join(findings))
    require(
        (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
        "Unexpected Lean toolchain pin",
    )
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = PRINT.findall(audit_text)
    require(len(MAIN_TARGETS) == 50 and Counter(explicit) == Counter(MAIN_TARGETS),
            f"Audit targets differ: {set(explicit) ^ set(MAIN_TARGETS)}")
    rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"
    config = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    require(f'rev = "{rev}"' in config and f'name = "{PACKAGE}"' in config, "Package or revision mismatch")
    for flag in ('name = "bes_pi8"', 'autoImplicit = false', 'relaxedAutoImplicit = false',
                 '[[lean_lib]]', 'defaultTargets = ["BESPi8"]'):
        require(flag in config.splitlines(), "Missing config setting " + flag)
    manifest = ROOT / "lake-manifest.json"
    require(sha256(manifest) == "2d3ee2fccfad378b3904e24a8e0a9fd10880c779da47ced7d5a50b379aacaf31", "Reference manifest differs")
    package = ROOT / PACKAGE
    for path in files:
        body = path.read_text(encoding="utf-8")
        require(body.startswith("module\n\npublic import ") and "@[expose] public section" in body,
                f"Wrong module header in {path}")
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace(os.sep, "."): p for p in files}
    visited = set()
    def visit(name, ancestors):
        require(name in modules, f"Unresolved import {name}")
        require(name not in ancestors, f"Cycle of imports through {name}")
        if name in visited:
            return
        body = modules[name].read_text(encoding="utf-8")
        for mod in re.findall(r"^public import (\S+)$", body, re.MULTILINE):
            if mod != "Mathlib":
                visit(mod, ancestors | {name})
        visited.add(name)
    require(re.findall(r"^public import (\S+)$", modules[PACKAGE].read_text(), re.M) == [AUDIT],
            "The only root import must be BESPi8.Audit")
    visit(PACKAGE, set())
    require(visited == set(modules), f"Unreachable source modules: {set(modules)-visited}")
    specs = (package / "SpecGates.lean").read_text(encoding="utf-8")
    main = (package / "Main.lean").read_text(encoding="utf-8")
    for t in MAIN_TARGETS[:HEADLINES]:
        name = t.split(".")[-1]
        require(f"def {name} : Prop :=" in specs, f"Missing specification of {name}")
        require(f"theorem {name} : SpecGate.{name} :=" in main, f"Missing headline {name}")
        require(f"theorem spec_gate_{name} :" in audit_text, f"Missing specification gate for {name}")
    require(audit_text.count(") := rfl") == HEADLINES, f"Expected {HEADLINES} definitional gates")
    for name in modules:
        code = modules[name].read_text()
        require(not re.search(r"^(?!public import)(?:(?:private|meta|public)\s+)*import\s", code, re.M),
                "Non-public import in " + name)
        require(not re.search(r"^\s*(?:#eval|run_cmd|elab|macro|syntax)\b", code, re.M),
                "Unexpected elaboration command in " + name)
    declarations = set()
    for name,path in modules.items():
        if name != AUDIT:
            declarations.update(re.findall(r"^(?:noncomputable )?(?:def|abbrev|theorem) (\w+)",
                                path.read_text(), re.M))
    for segment in audit_text.split("theorem spec_gate_")[1:]:
        body = segment.split(") := rfl", 1)[0]
        require(body.count("SpecGate.") == 1 and "BESPi8." not in body,
                "Native gate refers to a custom definition on the right")
        rhs = body.split("=", 1)[1]
        foreign = declarations.intersection(re.findall(r"\b\w+\b", rhs))
        require(not foreign, "Package identifier in native proposition: " + repr(foreign))
    from generate_gates import native
    from generate_catalogue import SHARDS, code, packed_hist, hexes, plan_data, indices, gen
    from profile_dfs import catalogue
    require(audit_text == native(), "Native gate source or literal data differ from the reference")
    with tempfile.TemporaryDirectory(prefix="bes-rows-") as tmp:
        regenerated = Path(tmp)
        gen(regenerated, verbose=False)
        made = list(regenerated.rglob("*.lean"))
        require(len(made) == SHARDS+3, "Unexpected generator output count")
        for path in made:
            rel = path.relative_to(regenerated)
            require(path.read_bytes() == (package/rel).read_bytes(), f"Regeneration differs for {rel}")
    rows = list(catalogue())
    require(len(rows) == 5683 and len({code(n,e) for n,e,_ in rows}) == 5683, "Bad C1 size")
    order = indices(rows)
    for i in range(SHARDS):
        text = (package / "C1Shards" / f"Shard{i+1:02d}.lean").read_text()
        cases = [rows[k] for k in order[i]]
        require(f"def shard{i+1:02d} : List ℕ := " + hexes([code(n,e) for n,e,_ in cases]) in text,
                f"Incorrect C1 shard {i+1}")
        for j,(n,es,hist) in enumerate(cases):
            rid = f"row_{order[i][j]+1:04d}"
            expected = (f"theorem {rid} : BaseResult roots8 {hex(code(n,es))} :=\n"
                        f"  base_sound (h := {hex(packed_hist(hist))}) (by decide +kernel)")
            require(expected in text and f"cons_base {rid} (" in text, f"Bad row proof {rid}")
    second, anchors, links = plan_data()
    text = (package / "C2Verify.lean").read_text()
    require("def C2 : List ℕ := " + hexes(second) in text, "Incorrect C2 literals")
    require(len(anchors) == 157 and sum(2 * len(r) for r in links) == 1614, "Bad gluing coverage")
    require(text.count("second_sound (by decide +kernel)") == 294, "Incomplete C2 checks")
    require("theorem verified_bundle" in audit_text, "Missing bundle")
    return {
        "reachable": len(visited),
        "gate_sources": HEADLINES,
        "static_targets": len(explicit),
        "mathlib_revision": rev,
        "file_count": len(files),
        "total_lines": sum(counts.values()),
        "per_file_lines": counts,
        "source_sha256": digests,
        "forbidden_constructs": 0,
    }


def check_axioms(lake, env):
    lean = [lake, "env", "lean", "--stdin"]
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = sorted(set(PRINT.findall(audit_text)))
    for req in MAIN_TARGETS:
        require(req in explicit, f"Missing #print axioms for {req} in Audit.lean")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in explicit)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(explicit) == set(found), f"Axiom output mismatch: missing={set(explicit)-set(found)}")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return explicit, found, output


def inspect_export(path: Path, targets: set[str]):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"), f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(
                        kind == "thm" and "type" in decl and "value" in decl,
                        f"{name} is missing an exported theorem type or proof",
                    )
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {
        "lean_version": VERSION,
        "lean_githash": meta["lean"]["githash"],
        "exporter": meta["exporter"],
        "format": meta["format"],
        "bytes": path.stat().st_size,
        "lines": lines,
        "sha256": digest.hexdigest(),
        "axioms": sorted(assumptions),
        "targets": sorted(found),
        "decl_counts": dict(counts),
        "total_exported_decls": sum(counts.values()),
    }


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true", help="Run only static source hygiene checks.")
    parser.add_argument("--fresh", action="store_true", help="Also recheck Audit from scratch with leanchecker --fresh.")
    parser.add_argument("--threads", type=int, default=4, help="Rust nanoda_bin checker threads.")
    parser.add_argument("--json-out", type=Path, default=ROOT / "lean_audit_report.json")
    parser.add_argument("--nanoda-out", type=Path, default=ROOT / "nanoda_report.txt")
    parser.add_argument("--axioms-out", type=Path, default=ROOT / "axioms_report.txt")
    parser.add_argument("--archive", type=Path, help="Optionally retain the replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()

    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.", flush=True)
    if args.static_only:
        print(f"Forbidden constructs: {report['forbidden_constructs']}. Lean v{VERSION}, "
              f"Mathlib {report['mathlib_revision'][:8]}, manifest and {report['static_targets']} print targets checked.")
        print(f"Reachable: {report['reachable']}/{report['file_count']}. "
              f"Native rfl gate sources: {HEADLINES}/{HEADLINES}. C1 5683, C2 294, oriented links 1614.")
        print("Source checks only. Elaboration, warnings, proof dependencies and kernel replay are untested.")
        return

    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(args.threads)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    t = time.monotonic()
    checked([lake, "--wfail", "build", PACKAGE], env)
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    targets, axioms, axioms_text = check_axioms(lake, env)
    args.axioms_out.write_text(axioms_text, encoding="utf-8")
    report.update(axioms=axioms, explicit_audit_targets=targets)
    print(f"Build and theorem axiom checks passed for {len(targets)} audit targets.", flush=True)

    with tempfile.TemporaryDirectory(prefix="bes-pi8-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run(
                [lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                cwd=ROOT,
                env=env,
                stdout=out,
                check=True,
            )
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(
            f"Checked proof export {report['export']['sha256']} ({report['export']['total_exported_decls']} decls).",
            flush=True,
        )
        for binary in ("leanchecker", "leanchecker-paranoid"):
            report[binary + "_from_export"] = replay(
                binary + " --from-export",
                [bins[binary], "--from-export", str(export)],
                env,
            )
            replay_data = report[binary + "_from_export"]
            KERNEL_REPORTS[binary].write_text(
                f"{PACKAGE} {binary} --from-export\n"
                f"Lean v{VERSION}\nExport SHA-256: {report['export']['sha256']}\n"
                f"Exit code: {replay_data['exit_code']}\nSeconds: {replay_data['seconds']}\n"
                f"{replay_data['output']}\n", encoding="utf-8")
        if args.fresh:
            report["leanchecker_fresh"] = replay(
                "lake env leanchecker --fresh " + AUDIT,
                [lake, "env", "leanchecker", "--fresh", AUDIT],
                env,
            )
        config = Path(tmp) / "nanoda.json"
        config.write_text(
            json.dumps(
                {
                    "export_file_path": str(export),
                    "permitted_axioms": sorted(ALLOWED),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_to_stdout": True,
                    "print_success_message": True,
                    "num_threads": args.threads,
                }
            )
        )
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(
            count == report["export"]["total_exported_decls"],
            f"Rust declaration count {count} disagrees with NDJSON inventory {report['export']['total_exported_decls']}",
        )
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        args.nanoda_out.write_text(
            f"{PACKAGE} Quadruple-Kernel & nanoda_bin Verification Report\n"
            f"=============================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"Exported targets: {', '.join(targets)}\n"
            f"Exported axioms: {', '.join(report['export']['axioms'])}\n"
            f"Total exported declarations: {count}\n"
            f"leanchecker --from-export: PASS ({report['leanchecker_from_export']['seconds']}s)\n"
            f"leanchecker-paranoid --from-export: PASS ({report['leanchecker-paranoid_from_export']['seconds']}s)\n"
            f"nanoda_bin: PASS ({nanoda['seconds']}s) — {nanoda['output']}\n",
            encoding="utf-8",
        )
        if args.archive:
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)

    report["elapsed_seconds"] = elapsed(started)
    args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"All requested checks passed. Rust checked {count} declarations with zero errors.", flush=True)


if __name__ == "__main__":
    main()
