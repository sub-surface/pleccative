r"""lean_refs.py -- check that every Lean name cited in the v4 paper exists in lean/*.lean.

Scans paper/book/*.tex and paper/gen/*.tex for \lean{...} and \Lean{...}. A citation may be "Ns.name" or a bare name,
and a comma list "Ns.a, b, c" where later names inherit the namespace of the first.
Prints one line per name (ok / MISSING) and exits 1 if anything is missing.
Run:  python code/lean_refs.py
"""
import glob, os, re, sys
sys.stdout.reconfigure(encoding="utf-8")

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..")
NS = {"Arms.lean": "Arms", "Plane.lean": "Plec", "Exponent.lean": "PlecExp", "OtoorsTypst.lean": "OtoorsTypst"}

decl = re.compile(r"^(?:noncomputable\s+)?(?:theorem|lemma|def|instance|abbrev|structure)\s+([^\s:({]+)", re.M)
known = {}  # bare name -> set of namespaces
for f, ns in NS.items():
    src = open(os.path.join(ROOT, "lean", f), encoding="utf8").read()
    for name in decl.findall(src):
        known.setdefault(name, set()).add(ns)
MATHLIB_OK = {"UniqueFactorizationMonoid P", "name"}  # instances / the preface's placeholder

cite = re.compile(r"\\[lL]ean\{([^}]*)\}")
missing, seen = [], 0
for tex in sorted(glob.glob(os.path.join(ROOT, "paper", "book", "*.tex")) + glob.glob(os.path.join(ROOT, "paper", "gen", "*.tex"))):
    for m in cite.finditer(open(tex, encoding="utf8").read().replace(r"\ensuremath{\omega}", "ω")):
        body = m.group(1).replace(r"\_", "_").replace(r"\ensuremath{\omega}", "ω")
        ns = None
        for part in [p.strip() for p in body.split(",")]:
            if part in MATHLIB_OK:
                continue
            if "." in part:
                ns, name = part.split(".", 1)
            else:
                name = part
            seen += 1
            ok = name in known and (ns is None or ns in known[name])
            print(f"{'ok     ' if ok else 'MISSING'} {os.path.basename(tex):12s} {ns or '?'}.{name}")
            if not ok:
                missing.append((tex, ns, name))
print(f"\n{seen} citations, {len(missing)} missing")
sys.exit(1 if missing else 0)
