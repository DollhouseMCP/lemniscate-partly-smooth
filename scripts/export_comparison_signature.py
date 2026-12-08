#!/usr/bin/env python3
"""Convert the frozen proposition exports into con-leche comparison holes."""

import json
import sys

endpoints = {
    "partlyDyadic": "omega_partly_dyadic",
    "pureDyadic": "omega_pure_dyadic",
    "irrationalityExponent": "omega_dyadic_irrationality_exponent",
    "approximationExponent": "omega_dyadic_approximation_exponent",
}

names = {0: ""}
project = "LemniscateDyadic"
holes = {}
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
    elif '"def":' in line:
        record = json.loads(line)
        declaration = record.get("def")
        if declaration is not None and declaration["name"] in holes:
            name = declaration["name"]
            line = json.dumps({"axiom": {
                "name": name,
                "levelParams": declaration["levelParams"],
                "type": declaration["value"],
                "isUnsafe": False,
            }}) + "\n"
            converted.add(holes[name])
    sys.stdout.write(line)

if converted != set(endpoints.values()):
    raise SystemExit("The export must contain all four frozen propositions.")
