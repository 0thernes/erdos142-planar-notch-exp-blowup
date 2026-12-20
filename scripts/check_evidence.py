"""Audit the tracked checkout, release fields and live dependency reports. Python 3.11+."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "CHECKSUMS.sha256"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    return (ROOT / path).read_text(encoding="utf8")


def command(args, stdin=None):
    proc = subprocess.run(args, cwd=ROOT, encoding="utf8", input=stdin,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, proc.stdout or str(args))
    return proc.stdout


def manifest(text, paths):
    entries = {}
    for row in text.splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", row)
        require(m, f"Malformed checksum row {row!r}")
        require(m[2] not in entries, f"Duplicate checksum for {m[2]}")
        entries[m[2]] = m[1]
    delta = (paths - {MANIFEST}) ^ set(entries)
    require(MANIFEST in paths and not delta, f"Manifest and Git differ {sorted(delta)}")
    for path, digest in entries.items():
        f = ROOT / path
        require(f.is_file() and not f.is_symlink(), f"Expected a regular file at {path}")
        require(hashlib.sha256(f.read_bytes()).hexdigest() == digest, f"Changed file {path}")
    return len(entries)


def cff(key):
    # The citation in this project uses quoted scalar fields on individual lines.
    hits = re.findall(r"^ *(?:- )?" + re.escape(key) + r': ("[^\n]+") *$', read("CITATION.cff"), re.M)
    require(len(hits) == 1, f"Missing or duplicate citation field {key}")
    return json.loads(hits[0])


def metadata(tag=None):
    lake = tomllib.loads(read("lakefile.toml"))
    zen = json.loads(read(".zenodo.json"))
    v = read("VERSION").strip().removeprefix("v")
    require(re.fullmatch(r"\d+\.\d+\.\d+", v), "Invalid release version")
    require(zen["version"] == cff("version") == lake["version"] == v, "Version drift")
    require(tag is None or tag == "v" + v, "Tag and version disagree")
    require(cff("title") == zen["title"], "Title mismatch")
    require(cff("license") == zen["license"], "License mismatch")
    require(len(zen["creators"]) == 1, "Review creator metadata")
    author = zen["creators"][0]
    require(cff("orcid") == "https://orcid.org/" + author["orcid"], "ORCID mismatch")
    require(cff("family-names") + ", " + cff("given-names") == author["name"], "Name drift")
    rel = zen["related_identifiers"]
    require(any(x["identifier"] == cff("repository-code") for x in rel), "Repository mismatch")
    require(all(x["relation"].lower() != "isidenticalto" for x in rel), "Fixed identity in template")
    return lake["name"]


def reports(text, names):
    pattern = r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])"
    rows = re.findall(pattern, text)
    require(names and len(set(names)) == len(names), "Empty or duplicate expected declarations")
    require([n for n, _ in rows] == names, "Missing, repeated or reordered report\n" + text)
    require(not re.sub(pattern, "", text).strip(), "Unexpected Lean output\n" + text)
    for name, raw in rows:
        items = [s.strip() for s in raw.split(",")] if raw else []
        require(len(items) == len(set(items)) and set(items) <= ALLOWED, (name, items))


def negative_controls():
    row = "'Example' depends on axioms: [propext,\n Quot.sound]"
    reports(row, ["Example"])
    for wrong in ("", row + row, row.replace("propext", "sorryAx"),
                  row.replace("propext", "Quot.sound"), "warning\n" + row):
        try:
            reports(wrong, ["Example"])
        except ValueError:
            continue
        raise RuntimeError("Malformed report accepted")
    for wrong in ("", "0" * 64 + "  VERSION\n", "bad line"):
        try:
            manifest(wrong, {MANIFEST, "VERSION"})
        except ValueError:
            continue
        raise RuntimeError("Invalid manifest accepted")


def live(module):
    core = re.findall(r"^#print axioms (\S+)$", read(module + "/VerifyAxioms.lean"), re.M)
    config = json.loads(read("comparator.json"))
    require(set(config["permitted_axioms"]) == ALLOWED, "Check comparator policy")
    cases = [("import " + module, core)]
    if "theorem_names" in config:
        require(config["solution_module"] == "Solution", "Unexpected root module")
        cases.append(("import Solution", config["theorem_names"]))
    else:
        require(config["solution"] == "lean/Solution.lean", "Unexpected solution")
        cases.append((read("lean/Solution.lean"), config["targets"]))
    for source, names in cases:
        require(all(re.fullmatch(r"[\w.']+", name) for name in names), "Unexpected name")
        src = source + "\n" + "".join(f"#print axioms {name}\n" for name in names)
        text = command(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], src)
        reports(text, names)
        print(text.strip())
    print(f"Verified {len(core)} core and {len(cases[1][1])} comparator dependency reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="run after lake build")
    parser.add_argument("--tag", help="expected release tag")
    args = parser.parse_args()
    negative_controls()
    module = metadata(args.tag)
    paths = set(command(["git", "ls-files", "-z"]).rstrip("\0").split("\0"))
    count = manifest(read(MANIFEST), paths)
    print(f"Checked {count} Git file digests, release fields and negative controls.")
    if args.lean:
        live(module)
