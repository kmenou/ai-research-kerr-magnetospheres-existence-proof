"""Verify root coverage and axiom declarations in a Lean 4 NDJSON export."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


def check(need, path):
    roots = set(need.read_text(encoding="utf-8").splitlines())
    if not roots or "" in roots:
        raise ValueError("Empty root list")
    names = {0: ""}
    decls = {}
    axioms = set()
    digest = hashlib.sha256()

    def record(kind, d):
        full = names[d["name"]]
        if full in decls:
            raise ValueError(f"Duplicate declaration {full}")
        if d.get("isUnsafe") or d.get("safety", "safe") != "safe":
            raise ValueError(f"Unsafe declaration {full}")
        decls[full] = kind
        if kind == "axiom":
            axioms.add(full)

    with path.open("rb") as stream:
        first = next(stream)
        digest.update(first)
        meta = json.loads(first)["meta"]
        print(json.dumps(meta, sort_keys=True))
        if meta["format"]["version"] != "3.1.0" or meta["lean"]["version"] != "4.24.0":
            raise ValueError("Unexpected export format or Lean version")
        for line in stream:
            digest.update(line)
            # Ignore expression and universe nodes. Nanoda reads the entire file.
            if b'"ie":' in line or b'"il":' in line:
                continue
            obj = json.loads(line)
            if "in" in obj:
                node = obj.get("str") or obj["num"]
                prefix = names[node["pre"]]
                suffix = node["str"] if "str" in node else str(node["i"])
                names[obj["in"]] = prefix + "." + suffix if prefix else suffix
            elif "inductive" in obj:
                for group in ("types", "ctors", "recs"):
                    for item in obj["inductive"][group]:
                        record(group, item)
            else:
                (kind,) = obj
                if kind not in {"axiom", "def", "thm", "quot", "opaque"}:
                    raise ValueError(kind)
                record(kind, obj[kind])
    missing = roots.difference(decls)
    if missing:
        raise ValueError(f"Missing {len(missing)} roots, e.g. {sorted(missing)[:6]}")
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"Unexpected axiom inventory {axioms}")
    print("Export SHA256 ", digest.hexdigest())
    print("All declarations ", len(decls), sorted(Counter(decls.values()).items()))
    print("Project roots ", len(roots), sorted(Counter(decls[n] for n in roots).items()))
    print("Axioms ", sorted(axioms))
    print("PASS    All project declarations present in the export")


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))

