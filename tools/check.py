"""check.py -- run every check in the repo, in one go.

    python tools/check.py          everything (about a minute)
    python tools/check.py --fast   skip the slow ledgers (verify, axioms)
    python tools/check.py --only terms,lean     run some checks by name

Checks:
    gen       generated files match data/*.toml               (tools/gen.py --check)
    vectors   site/test/vectors.json matches code/pleccative.py (tools/vectors.py --check)
    terms     no retired terms outside history                 (data/terms.toml)
    lean      every Lean name cited anywhere exists in lean/   (book, canon, community, site, data)
    ledgers   every claims ledger in code/ passes
    typst     every .typ document compiles                     (skipped if typst is missing)
    otoors    triaxial.typ, planar.typ and lean/OtoorsTypst.lean cite each other, certificate current
    site      node --test site/test/                           (skipped if node is missing)
Exit status 1 if anything fails. The same script runs in CI (.github/workflows/check.yml).
"""
import fnmatch, glob, os, re, shutil, subprocess, sys, time, tomllib

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.stdout.reconfigure(encoding="utf-8")
FAST = "--fast" in sys.argv
ONLY = None
if "--only" in sys.argv:
    ONLY = set(sys.argv[sys.argv.index("--only") + 1].split(","))
PY = sys.executable
results = []


def rel(p):
    return os.path.relpath(p, ROOT).replace(os.sep, "/")


def tracked_text_files():
    """Files git knows about (tracked or untracked-but-not-ignored); falls back to a walk."""
    try:
        out = subprocess.run(["git", "ls-files", "-co", "--exclude-standard"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf8", check=True).stdout.split("\n")
        files = [f for f in out if f]
    except Exception:
        files = [rel(p) for p in glob.glob(os.path.join(ROOT, "**", "*"), recursive=True)]
    exts = (".md", ".tex", ".typ", ".astro", ".js", ".mjs", ".py", ".lean", ".toml", ".yml", ".json")
    return [f for f in files if f.endswith(exts) and os.path.isfile(os.path.join(ROOT, f))]


def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, encoding="utf8", errors="replace")
    return p.returncode, (p.stdout + p.stderr).strip()


def check(name):
    def deco(fn):
        if ONLY and name not in ONLY:
            return fn
        t0 = time.time()
        try:
            ok, msg = fn()
        except Exception as e:
            ok, msg = False, f"crashed: {e!r}"
        results.append((name, ok, msg))
        print(f"[{'PASS' if ok else 'FAIL'}] {name:8s} {time.time() - t0:5.1f}s  {msg.splitlines()[0] if msg else ''}")
        if not ok and msg and "\n" in msg:
            print("    " + "\n    ".join(msg.splitlines()[1:40]))
        return fn
    return deco


# ------------------------------------------------------------------------------------------------ gen, vectors
@check("gen")
def _():
    code, out = run([PY, "tools/gen.py", "--check"])
    return code == 0, out


@check("vectors")
def _():
    code, out = run([PY, "tools/vectors.py", "--check"])
    return code == 0, out


# ------------------------------------------------------------------------------------------------ terms
HISTORY = ["notes/*", "paper/archive/*", "hackenbush/research/*"]


@check("terms")
def _():
    with open(os.path.join(ROOT, "data", "terms.toml"), "rb") as f:
        rules = tomllib.load(f)["retired"]
    hits = []
    for f in tracked_text_files():
        if any(fnmatch.fnmatch(f, g) for g in HISTORY) or f.endswith(".json"):
            continue
        lines = open(os.path.join(ROOT, f), encoding="utf8", errors="replace").read().split("\n")
        for r in rules:
            if any(fnmatch.fnmatch(f, g) for g in r.get("except", [])):
                continue
            pat = re.compile(r["pattern"])
            for i, line in enumerate(lines, 1):
                if pat.search(line) and not any(re.search(a, line) for a in r.get("allow", [])):
                    hits.append(f"{f}:{i}: {line.strip()[:90]}   -> {r['use']}")
    return not hits, (f"{len(hits)} retired term(s)\n" + "\n".join(hits)) if hits else "no retired terms"


# ------------------------------------------------------------------------------------------------ lean names
def lean_names():
    decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
                      r"(?:theorem|lemma|def|instance|abbrev|structure|inductive)\s+([^\s:({]+)", re.M)
    names = set()
    for f in glob.glob(os.path.join(ROOT, "lean", "*.lean")):
        names.update(decl.findall(open(f, encoding="utf8").read()))
    return names


@check("lean")
def _():
    code, out = run([PY, "code/lean_refs.py"])
    book_line = out.splitlines()[-1] if out else ""
    known = lean_names()
    # names that look like Lean theorems (snake_case with an underscore) in backticks / <code>, outside the book
    not_lean = {os.path.splitext(os.path.basename(p))[0] for p in glob.glob(os.path.join(ROOT, "**", "*.*"), recursive=True)
                if "node_modules" not in p}
    not_lean |= {"lean_refs", "base_version", "next_cursor", "results_race", "race_curves", "snake_case"}
    tick = re.compile(r"`([A-Za-z][A-Za-z0-9_'′.]*_[A-Za-z0-9_'′]+)`|<code>([A-Za-z][A-Za-z0-9_'′.]*_[A-Za-z0-9_'′]+)</code>")
    missing = []
    for f in tracked_text_files():
        if not f.endswith((".md", ".typ", ".astro")) or any(fnmatch.fnmatch(f, g) for g in HISTORY):
            continue
        for i, line in enumerate(open(os.path.join(ROOT, f), encoding="utf8").read().split("\n"), 1):
            for m in tick.finditer(line):
                n = (m.group(1) or m.group(2)).split(".")[-1].replace("′", "'")
                if n not in known and n not in not_lean and not n.isupper():   # ALL_CAPS = env vars, constants
                    missing.append(f"{f}:{i}: `{n}` is not in lean/")
    with open(os.path.join(ROOT, "data", "scorecard.toml"), "rb") as fh:
        for r in tomllib.load(fh)["row"]:
            for n in r["lean"]:
                if n.split(".")[-1] not in known:
                    missing.append(f"data/scorecard.toml: `{n}` ({r['property']}) is not in lean/")
    ok = code == 0 and not missing
    msg = f"book: {book_line}; elsewhere: {len(missing)} unknown"
    if code != 0:
        msg += "\n" + "\n".join(l for l in out.splitlines() if l.startswith("MISSING"))
    return ok, msg + ("\n" + "\n".join(missing) if missing else "")


# ------------------------------------------------------------------------------------------------ ledgers
LEDGERS = [("verify.py", ["--quick"]), ("arms_check.py", []), ("v4_check.py", []), ("exponents_check.py", []),
           ("foundations_check.py", []), ("axioms_check.py", []), ("identities_check.py", [])]
SLOW = {"verify.py", "axioms_check.py"}


@check("ledgers")
def _():
    bad, ran = [], 0
    for script, args in LEDGERS:
        if FAST and script in SLOW:
            continue
        code, out = run([PY, script] + args, cwd=os.path.join(ROOT, "code"))
        ran += 1
        if code != 0 or re.search(r"\bFAIL\b", out):
            bad.append(f"{script}: exit {code}\n      " + "\n      ".join(l for l in out.splitlines() if "FAIL" in l)[:2000])
    return not bad, f"{ran - len(bad)}/{ran} ledgers pass" + ("\n" + "\n".join(bad) if bad else "")


# ------------------------------------------------------------------------------------------------ typst
@check("typst")
def _():
    exe = shutil.which("typst")
    if not exe:
        return True, "skipped (typst not found)"
    import tempfile
    docs = [f for f in tracked_text_files() if f.endswith(".typ")] or \
           [rel(p) for p in glob.glob(os.path.join(ROOT, "**", "*.typ"), recursive=True)]
    bad = []
    with tempfile.TemporaryDirectory() as tmp:
        for f in docs:
            code, out = run([exe, "compile", f, os.path.join(tmp, "out.pdf")])
            if code:
                bad.append(f"{f}\n      " + out[:800])
    return not bad, f"{len(docs) - len(bad)}/{len(docs)} Typst documents compile" + ("\n" + "\n".join(bad) if bad else "")


# ------------------------------------------------------------------------------------------------ otoors
@check("otoors")
def _():
    code, out = run([PY, "tools/otoors_cert.py", "--check"])
    return code == 0, out


# ------------------------------------------------------------------------------------------------ site
@check("site")
def _():
    node = shutil.which("node")
    if not node:
        return True, "skipped (node not found)"
    tests = sorted(glob.glob(os.path.join(ROOT, "site", "test", "*.test.mjs")))
    code, out = run([node, "--test"] + tests)
    summary = " ".join(l.strip("ℹ ").strip() for l in out.splitlines() if re.match(r"ℹ (tests|pass|fail) ", l))
    return code == 0, summary + ("\n" + out[-3000:] if code else "")


nfail = sum(not ok for _, ok, _ in results)
print(f"\n{len(results) - nfail}/{len(results)} checks pass")
sys.exit(1 if nfail else 0)
