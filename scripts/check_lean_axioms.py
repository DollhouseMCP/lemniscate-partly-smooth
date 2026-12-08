#!/usr/bin/env python3
"""Require the standard Lean dependencies for every declaration in Axioms.lean."""

from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
declarations = re.findall(r"^#print axioms (\S+)$", (root / "Axioms.lean").read_text(), re.M)
records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text())
reported = {name: set(dependencies.split(", ")) for name, dependencies in records}
allowed = {"propext", "Classical.choice", "Quot.sound"}

if not declarations or len(set(declarations)) != len(declarations):
    raise SystemExit("Expected a nonempty list of distinct declarations.")
if len(records) != len(declarations) or set(declarations) != reported.keys():
    raise SystemExit("The audit output is missing declarations or contains unexpected records.")
for name in declarations:
    if reported[name] != allowed:
        raise SystemExit(f"{name} depends on {sorted(reported[name])}, expected {sorted(allowed)}")
print(f"Verified the dependency set of {len(declarations)} declarations.")
