"""build.py -- build things in the right order.

    python tools/build.py gen               regenerate files from data/*.toml (and the site's test vectors)
    python tools/build.py paper [names]     gen, then latexmk every document in paper/ (or just the named ones)
    python tools/build.py site              gen, then the site (npm run build; copies the PDFs in)
    python tools/build.py lean              compile lean/*.lean in WSL (needs the Mathlib project, see lean/README.md)
    python tools/build.py all               gen, paper, site

Figures are not rebuilt here: each figure script in code/ is run by hand when its picture changes.
Deploying stays manual: `npx wrangler deploy` from the repo root.
"""
import os, subprocess, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
PY = sys.executable
DOCS = ["pleccative", "primer", "cheatsheet-arms", "cheatsheet-plane", "exponents", "mandelbrot",
        "primes-poster"]
LEAN = ["Plane.lean", "Arms.lean", "Exponent.lean", "OtoorsTypst.lean"]
LEAN_PROJECT = os.environ.get("PLEC_LEAN_PROJECT", "~/rh/stage/landau")   # a Lake project with Mathlib (WSL)


def sh(cmd, cwd=ROOT):
    print("$", " ".join(cmd), f"   (in {os.path.relpath(cwd, ROOT)})")
    r = subprocess.run(cmd, cwd=cwd, shell=(os.name == "nt" and cmd[0] in ("npm", "npx")))
    if r.returncode:
        sys.exit(f"failed: {' '.join(cmd)}")


def gen():
    sh([PY, "tools/gen.py"])
    sh([PY, "tools/vectors.py"])


def paper(names):
    gen()
    for d in names or DOCS:
        sh(["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", d + ".tex"], cwd=os.path.join(ROOT, "paper"))


def site():
    gen()
    sh(["npm", "run", "build"], cwd=os.path.join(ROOT, "site"))


def lean():
    root = ROOT.replace("\\", "/")
    wsl = "/mnt/" + root[0].lower() + root[2:] if os.name == "nt" else root
    for f in LEAN:
        cmd = f'cd {LEAN_PROJECT} && lake env lean "{wsl}/lean/{f}"'
        sh(["wsl", "-e", "bash", "-lc", cmd] if os.name == "nt" else ["bash", "-lc", cmd])


if __name__ == "__main__":
    what, rest = (sys.argv[1] if len(sys.argv) > 1 else "help"), sys.argv[2:]
    if what == "gen":
        gen()
    elif what == "paper":
        paper(rest)
    elif what == "site":
        site()
    elif what == "lean":
        lean()
    elif what == "all":
        paper([]); site()
    else:
        print(__doc__)
