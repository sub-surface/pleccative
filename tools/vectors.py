"""vectors.py -- reference answers from code/pleccative.py for the site's JavaScript engines.

    python tools/vectors.py           write site/test/vectors.json
    python tools/vectors.py --check   exit 1 if the file is stale

site/test/engines.test.mjs checks site/src/scripts/arms.js and playmath.js against this file, so the Python
reference and the site cannot silently disagree. Numbers are [ray, size] with rays 0, 1, 2 = +, |, -.
"""
import itertools, json, os, random, sys
from fractions import Fraction as Fr

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.path.insert(0, os.path.join(ROOT, "code"))
import pleccative as P

NUMS = [P.ZERO] + [(s, Fr(r)) for s in range(3) for r in (1, 2, 3, 5)]


def enc(x):
    return [x[0] if x[1] else 0, int(x[1]) if x[1].denominator == 1 else float(x[1])]


rng = random.Random(2026)
data = {
    "combine": [[enc(x), enc(y), enc(P.oplus(x, y))] for x, y in itertools.product(NUMS, NUMS)],
    "multiply": [[enc(x), enc(y), enc(P.tmul(x, y))] for x, y in itertools.product(NUMS, NUMS)],
    "anticombine": [[enc(b), enc(a), sorted(enc(z) for z in P.anticombine(b, a))]
                    for b, a in itertools.product(NUMS, NUMS)],
    "flat": [],
}
for n in (2, 3, 3, 4, 5) * 12:
    xs = [rng.choice(NUMS) for _ in range(n)]
    data["flat"].append([[enc(x) for x in xs], enc(P.osum(*xs))])

text = json.dumps(data, separators=(",", ":")) + "\n"
path = os.path.join(ROOT, "site", "test", "vectors.json")
old = open(path, encoding="utf8").read() if os.path.exists(path) else None
if "--check" in sys.argv:
    if old != text:
        print("site/test/vectors.json is stale: run python tools/vectors.py")
        sys.exit(1)
    print("vectors up to date")
elif old != text:
    with open(path, "w", encoding="utf8", newline="\n") as f:
        f.write(text)
    print(f"wrote site/test/vectors.json ({sum(len(v) for v in data.values())} cases)")
else:
    print("vectors up to date")
