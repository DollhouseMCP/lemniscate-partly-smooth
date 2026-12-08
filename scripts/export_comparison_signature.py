#!/usr/bin/env python3
"""Prepare con-leche comparison inputs from the Mathlib-only statements."""

import json
from pathlib import Path
import re
import sys

endpoints = {
    "partlyDyadic": "omega_partly_dyadic",
    "pureDyadic": "omega_pure_dyadic",
    "irrationalityExponent": "omega_dyadic_irrationality_exponent",
    "approximationExponent": "omega_dyadic_approximation_exponent",
}


def signature_source():
    """Keep the propositions in binder types, where Lean leaves proofs inline."""
    spec = Path(__file__).resolve().parents[1] / "LemniscateDyadic" / "Spec.lean"
    source = spec.read_text()
    statements = dict(re.findall(r"^def (\w+) : Prop :=\n(.*?)(?=\n\n)", source, re.M | re.S))
    if statements.keys() != endpoints.keys():
        raise SystemExit("The specification must contain all four frozen propositions.")
    header = source[:source.index("def ")]
    print(header, end="")
    for name, statement in statements.items():
        print(f"theorem {name} (_ :\n{statement}) : True := True.intro\n")
    print("end LemniscateDyadic.Spec")


def signature_records():
    """Use each binder as a challenge hole, outside the Lean solution."""
    names = {0: ""}
    project = "LemniscateDyadic"
    holes = {}
    binder_types = {}
    converted = set()

    for line in sys.stdin:
        if '"in":' in line and '"str":' in line:
            record = json.loads(line)
            if "in" in record and "str" in record:
                segment = record["str"]
                parent = names.get(segment["pre"])
                if parent is not None:
                    names[record["in"]] = ".".join(filter(None, (parent, segment["str"])))
                if parent == project:
                    project_id = segment["pre"]
                if parent == f"{project}.Spec" and segment["str"] in endpoints:
                    holes[record["in"]] = endpoints[segment["str"]]
                    record["str"] = {"pre": project_id, "str": holes[record["in"]]}
                    line = json.dumps(record) + "\n"
        elif '"forallE":' in line:
            record = json.loads(line)
            if "forallE" in record and "ie" in record:
                binder_types[record["ie"]] = record["forallE"]["type"]
        elif '"thm":' in line:
            record = json.loads(line)
            declaration = record.get("thm")
            if declaration is not None and declaration["name"] in holes:
                name = declaration["name"]
                line = json.dumps({"axiom": {
                    "name": name,
                    "levelParams": declaration["levelParams"],
                    "type": binder_types[declaration["type"]],
                    "isUnsafe": False,
                }}) + "\n"
                converted.add(holes[name])
        sys.stdout.write(line)

    if converted != set(endpoints.values()):
        raise SystemExit("The export must contain all four frozen propositions.")


if sys.argv[1:] == ["--source"]:
    signature_source()
elif len(sys.argv) == 1:
    signature_records()
else:
    raise SystemExit("Use --source to produce the Lean input or pipe in the exported records.")
