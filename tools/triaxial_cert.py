"""triaxial_cert.py -- keep the triaxial documents (paper/triaxial.typ, paper/planar.typ) and lean/Triaxial.lean in step,
and certify the Lean.

    python tools/triaxial_cert.py            run Lean, then write paper/cert/Triaxial.cert.json, lean/Triaxial.md
                                           and the picture paper/cert/Triaxial-map.png (tools/triaxial_map.py)
    python tools/triaxial_cert.py --check    no Lean: check citations both ways, and that the certificate is current

What is checked (both modes):
  * every name the document cites with #lean("...") is declared in the Lean file;
  * every declaration in the Lean file is cited by the document, or used by another declaration in the file
    (a "helper"). Anything else is dead weight and fails the check.
With Lean (default mode) it also compiles the file, fails on any error, warning or `sorry`, and records which
axioms each theorem depends on (Lean's `#print axioms`).
--check also fails if the certificate was made from a different version of the Lean file (by SHA-256).
"""
import datetime, hashlib, json, os, re, subprocess, sys, tempfile

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
LEAN = os.path.join(ROOT, "lean", "Triaxial.lean")
DOCS = [("paper/triaxial.typ", "Triaxial"), ("paper/planar.typ", "Planar")]   # (file, label used in the map)
JSON_OUT = os.path.join(ROOT, "paper", "cert", "Triaxial.cert.json")
MD_OUT = os.path.join(ROOT, "lean", "Triaxial.md")
NS = "Triaxial"
LAKE_DIR = "~/rh/stage/landau"           # a Lake project with Mathlib, inside WSL
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
sys.stdout.reconfigure(encoding="utf-8")

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|inductive)\s+([^\s:({]+)", re.M)


def parse_lean(src):
    """Declarations in order: name, kind, line, section, docstring, body (text up to the next declaration)."""
    decls, section = [], ""
    sections = [(m.start(), m.group(1).replace("-/", "").strip()) for m in re.finditer(r"^/-! ## (.+)$", src, re.M)]
    matches = list(DECL.finditer(src))
    for i, m in enumerate(matches):
        for pos, title in sections:
            if pos < m.start():
                section = title
        doc = ""
        before = src[:m.start()].rstrip()
        if before.endswith("-/"):
            start = before.rfind("/--")
            if start != -1 and "\n\n" not in before[start:]:
                doc = " ".join(before[start + 3:-2].split())
        end = matches[i + 1].start() if i + 1 < len(matches) else len(src)
        decls.append(dict(name=m.group(2), kind=m.group(1), line=src[:m.start()].count("\n") + 1,
                          section=section, doc=doc, plain=doc.replace("**", "").replace("`", ""),
                          body=src[m.end():end]))
    return decls


def parse_doc(src):
    """name -> list of the document's section titles that cite it with #lean("...")."""
    cites, heading = {}, "Introduction"
    for line in src.split("\n"):
        h = re.match(r"^(=+)\s+(.+?)\s*(<[^>]*>)?\s*$", line)
        if h and len(h.group(1)) == 1:
            heading = h.group(2).replace("$", "")
        for call in re.findall(r"#lean(?:for)?\(([^)]*)\)", line):
            for n in re.findall(r'"([^"]+)"', call):
                cites.setdefault(n, [])
                if heading not in cites[n]:
                    cites[n].append(heading)
    return cites


def code_only(text):
    """Lean source without comments and docstrings, so a name mentioned in prose doesn't count as a use."""
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def add_uses(decls):
    """d["uses"]: the earlier declarations that d's statement or proof refers to by name."""
    for i, d in enumerate(decls):
        code = code_only(d["body"])
        d["uses"] = [o["name"] for o in decls[:i]
                     if re.search(rf"(?<![\w.']){re.escape(o['name'])}(?![\w'])", code)]


def cross_check(decls, cites):
    names = {d["name"] for d in decls}
    errors = [f"the documents cite `{n}`, which is not in lean/Triaxial.lean" for n in cites if n not in names]
    add_uses(decls)
    for d in decls:
        if d["name"] in cites:
            d["role"], d["cited_in"] = "result", cites[d["name"]]
            continue
        used = any(d["name"] in o["uses"] for o in decls)
        if used:
            d["role"], d["cited_in"] = "helper", []
        else:
            errors.append(f"lean/Triaxial.lean:{d['line']}: `{d['name']}` is neither cited by paper/triaxial.typ / paper/planar.typ nor used in the file")
    return errors


def run_lean(decls):
    src = open(LEAN, encoding="utf8").read()
    thms = [d["name"] for d in decls if d["kind"] in ("theorem", "lemma")]
    probe = src.replace(f"end {NS}", "\n".join(f"#print axioms {n}" for n in thms) + f"\n\nend {NS}")
    tmp = os.path.join(tempfile.gettempdir(), "Triaxial_probe.lean")
    open(tmp, "w", encoding="utf8", newline="\n").write(probe)
    wsl_tmp = subprocess.run(["wsl", "-e", "wslpath", "-a", tmp.replace("\\", "/")], capture_output=True, text=True).stdout.strip()
    cmd = f'cd {LAKE_DIR} && lake env lean "{wsl_tmp}"; echo "@@VERSION"; lake env lean --version; echo "@@MANIFEST"; cat lake-manifest.json'
    out = subprocess.run(["wsl", "-e", "bash", "-lc", cmd], capture_output=True, text=True, encoding="utf8", errors="replace").stdout
    lean_out, rest = out.split("@@VERSION", 1)
    version, manifest = rest.split("@@MANIFEST", 1)
    problems = [l for l in lean_out.splitlines() if re.search(r":\d+:\d+: (error|warning)", l)]
    axioms = {}
    for m in re.finditer(rf"'{NS}\.([^']+)' depends on axioms: \[([^\]]*)\]", lean_out):
        axioms[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(rf"'{NS}\.([^']+)' does not depend on any axioms", lean_out):
        axioms[m.group(1)] = []
    missing = [n for n in thms if n not in axioms]
    if missing:
        problems.append(f"no axiom report for: {', '.join(missing)}")
    rev = ""
    try:
        rev = next(p["rev"] for p in json.loads(manifest)["packages"] if p["name"] == "mathlib")
    except Exception:
        pass
    return problems, axioms, version.strip(), rev


def write_outputs(decls, axioms, version, rev, sha):
    for d in decls:
        d["axioms"] = axioms.get(d["name"]) if d["kind"] in ("theorem", "lemma") else None
    thms = [d for d in decls if d["kind"] in ("theorem", "lemma")]
    nonstd = sorted({a for d in thms for a in (d["axioms"] or [])} - STANDARD_AXIOMS)
    cert = dict(
        file="lean/Triaxial.lean", sha256=sha, lean=version, mathlib=rev,
        date=datetime.date.today().isoformat(), errors=0, warnings=0, sorry=0,
        theorems=len(thms), definitions=len(decls) - len(thms),
        results=sum(d["role"] == "result" for d in decls), helpers=sum(d["role"] == "helper" for d in decls),
        axioms_used=sorted({a for d in thms for a in (d["axioms"] or [])}), nonstandard_axioms=nonstd,
        decls=[{k: d[k] for k in ("name", "kind", "line", "section", "doc", "plain", "role", "cited_in", "uses", "axioms")} for d in decls],
    )
    with open(JSON_OUT, "w", encoding="utf8", newline="\n") as f:
        json.dump(cert, f, ensure_ascii=False, indent=1)
        f.write("\n")
    L = ["# Map of `Triaxial.lean`", "",
         "_Generated by `python tools/triaxial_cert.py`; do not edit by hand._", "",
         "What the Lean file proves about triaxial arithmetic (`paper/triaxial.typ`, and `paper/planar.typ` for the plane), section by section.",
         "**Result** = cited in the document; **helper** = used by another proof here.", "",
         "## Certificate", "",
         f"- File: `lean/Triaxial.lean`, SHA-256 `{sha[:16]}…`",
         f"- Checked: {cert['date']} with {version}, Mathlib `{rev[:12]}`",
         f"- {cert['theorems']} theorems and {cert['definitions']} definitions; 0 errors, 0 warnings, 0 `sorry`",
         f"- Axioms used: {', '.join(cert['axioms_used']) or 'none'}"
         + (" (Lean's three standard axioms only)" if not nonstd else f"; **non-standard: {', '.join(nonstd)}**"),
         f"- Every declaration is cited by the document ({cert['results']}) or used by a proof here ({cert['helpers']}).", "",
         "![Dependency map: every declaration round a circle by section; curves join each one to what its proof uses]"
         "(Triaxial-map.png)", ""]
    sec = None
    for d in decls:
        if d["section"] != sec:
            sec = d["section"]
            L += [f"## {sec}", "", "| name | kind | what it says | in the document |", "|---|---|---|---|"]
        where = "; ".join(d["cited_in"]) if d["role"] == "result" else "_helper_"
        L.append(f"| `{d['name']}` | {d['kind']} | {d['doc'].replace('|', '\\|') or '—'} | {where} |")
        if d is decls[-1] or decls[decls.index(d) + 1]["section"] != sec:
            L.append("")
    open(MD_OUT, "w", encoding="utf8", newline="\n").write("\n".join(L))


def main():
    src = open(LEAN, encoding="utf8").read()
    sha = hashlib.sha256(src.replace("\r\n", "\n").encode("utf8")).hexdigest()
    decls = parse_lean(src)
    cites = {}
    for f, label in DOCS:
        for n, hs in parse_doc(open(os.path.join(ROOT, f), encoding="utf8").read()).items():
            cites.setdefault(n, []).extend(f"{label}: {h}" if label != "Triaxial" else h for h in hs)
    errors = cross_check(decls, cites)
    if "--check" in sys.argv:
        if not os.path.exists(JSON_OUT):
            errors.append("paper/cert/Triaxial.cert.json is missing: run python tools/triaxial_cert.py")
        else:
            cert = json.load(open(JSON_OUT, encoding="utf8"))
            if cert.get("sha256") != sha:
                errors.append("the certificate is for an older Triaxial.lean: run python tools/triaxial_cert.py")
            elif [d["name"] for d in cert["decls"]] != [d["name"] for d in decls] or \
                    [d.get("role") for d in cert["decls"]] != [d.get("role") for d in decls]:
                errors.append("the certificate's citations are out of date: run python tools/triaxial_cert.py")
        print("\n".join(errors) if errors else f"Triaxial: {len(decls)} declarations, citations match, certificate current")
        sys.exit(1 if errors else 0)
    if errors:
        print("\n".join(errors)); sys.exit(1)
    problems, axioms, version, rev = run_lean(decls)
    if problems:
        print("Lean did not certify the file:\n" + "\n".join(problems[:40])); sys.exit(1)
    write_outputs(decls, axioms, version, rev, sha)
    subprocess.run([sys.executable, os.path.join(ROOT, "tools", "triaxial_map.py")], check=True)
    print(f"certified {len(decls)} declarations; wrote paper/cert/Triaxial.cert.json and lean/Triaxial.md")


if __name__ == "__main__":
    main()
