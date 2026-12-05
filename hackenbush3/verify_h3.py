"""Checks for the three-player Hackenbush film (hackenbush3.py).

Rules: players R, G, B move in the cyclic order R -> G -> B (the turn of x|: + -> | -> |^2).
On your turn you cut one edge of your colour; whatever is no longer joined to the ground falls.
If it is your turn and you have no edge, you lose (exactly one loser).

Solver: L(position, mover) = set of players who can end up losing, when every player avoids
losing whenever some move lets them (and is otherwise indifferent). A singleton means the
position has a definite outcome; two elements means a kingmaker decides.
"""
import itertools
from functools import lru_cache

P = "RGB"
UNIT = {"R": (1, 0, 0), "G": (0, 1, 0), "B": (0, 0, 1)}


def make_game(edges):
    """edges: dict name -> (parent_name or None for ground, colour)."""
    children = {e: [f for f, (p, _) in edges.items() if p == e] for e in edges}

    def subtree(e):
        out, stack = set(), [e]
        while stack:
            x = stack.pop()
            out.add(x)
            stack += children[x]
        return out

    SUB = {e: frozenset(subtree(e)) for e in edges}

    @lru_cache(maxsize=None)
    def losers(alive, mover):
        mine = [e for e in alive if edges[e][1] == P[mover]]
        if not mine:
            return frozenset(P[mover])
        nxt = (mover + 1) % 3
        res = [losers(alive - SUB[e], nxt) for e in mine]
        good = [r for r in res if P[mover] not in r]
        pool = good if good else res
        return frozenset().union(*pool)

    return SUB, losers


def pure_loser(counts, mover=0):
    """Race rule: player i runs out at time 3*n_i + (i - mover) mod 3."""
    t = [3 * counts[i] + (i - mover) % 3 for i in range(3)]
    return P[min(range(3), key=lambda i: t[i])]


def score_loser(counts, mover=0):
    """Lowest directional score (own amount minus half of each other); ties to earliest mover."""
    s = [1.5 * counts[i] - sum(counts) / 2 for i in range(3)]
    return P[min(range(3), key=lambda i: (s[i], (i - mover) % 3))]


# ---------------------------------------------------------------- the film's main tree
MAIN = {
    # red limb (5)
    "rA": (None, "R"), "rB": ("rA", "R"), "rC": ("rA", "R"), "rD": ("rB", "R"), "rE": ("rB", "R"),
    # green limb (6): gC carries a 3-edge subtree (gC, gD, gE)
    "gA": (None, "G"), "gB": ("gA", "G"), "gF": ("gB", "G"), "gC": ("gA", "G"), "gD": ("gC", "G"), "gE": ("gC", "G"),
    # blue limb (4)
    "bA": (None, "B"), "bB": ("bA", "B"), "bC": ("bA", "B"), "bD": ("bC", "B"),
}
SCRIPT = ["rD", "gF", "bB", "rE", "gB", "bD", "rB", "gD", "bC", "rC", "gE", "bA", "rA", "gC"]


def check_main():
    SUB, losers = make_game(MAIN)
    alive = frozenset(MAIN)
    counts = [sum(1 for e in alive if MAIN[e][1] == c) for c in P]
    assert counts == [5, 6, 4], counts
    assert losers(alive, 0) == {"B"}, losers(alive, 0)
    assert pure_loser(counts) == "B" == score_loser(counts)
    rows = []
    for t, e in enumerate(SCRIPT):
        mover = t % 3
        assert MAIN[e][1] == P[mover], (t, e)
        assert SUB[e] & alive == {e}, f"{e} is not a leaf at move {t}"
        alive = alive - SUB[e]
        counts = [sum(1 for x in alive if MAIN[x][1] == c) for c in P]
        m = min(counts)
        red = tuple(c - m for c in counts)
        nxt = (t + 1) % 3
        assert losers(alive, nxt) == {"B"}
        assert pure_loser(counts, nxt) == "B" == score_loser(counts, nxt)
        rows.append((t, P[mover], e, tuple(counts), red))
    # after 14 moves Blue is to move with nothing left
    assert len(SCRIPT) % 3 == 2 and all(MAIN[e][1] != "B" for e in alive)
    # the blunder: Green cuts gC at move 4 (3 edges fall)
    alive4 = frozenset(MAIN) - {"rD", "gF", "bB", "rE"}
    after = alive4 - SUB["gC"]
    counts = [sum(1 for x in after if MAIN[x][1] == c) for c in P]
    assert counts == [3, 2, 3] and losers(after, 2) == {"G"}
    return rows


# ---------------------------------------------------------------- symmetric tree = 0
def check_zero():
    limb = {"A": None, "B": "A", "C": "A", "D": "C"}
    T = {}
    for c in P:
        for k, p in limb.items():
            T[c + k] = (None if p is None else c + p, c)
    _, losers = make_game(T)
    for mover in range(3):
        assert losers(frozenset(T), mover) == {P[mover]}   # whoever moves first loses


# ---------------------------------------------------------------- kingmaker
def check_kingmaker():
    K = {"r1": (None, "R"), "g1": ("r1", "G"), "r2": (None, "R"), "b1": ("r2", "B")}
    SUB, losers = make_game(K)
    full = frozenset(K)
    assert losers(full, 0) == {"G", "B"}
    assert losers(full - SUB["r1"], 1) == {"G"}
    assert losers(full - SUB["r2"], 1) == {"B"}
    # the same edge counts with separate colours: a definite outcome
    assert pure_loser((2, 1, 1)) == "G"


# ---------------------------------------------------------------- equivalence classes
def check_equivalence(N=6):
    rng = range(N)
    sig = lambda v, m: tuple(pure_loser((v[0] + x, v[1] + y, v[2] + z), m)
                             for x in rng for y in rng for z in rng)
    pts = list(itertools.product(rng, repeat=3))
    for m in range(3):
        for u in pts:
            for v in pts:
                same = sig(u, m) == sig(v, m)
                diag = u[0] - v[0] == u[1] - v[1] == u[2] - v[2]
                assert same == diag
        assert all(pure_loser(v, m) == score_loser(v, m) for v in pts)


def add360(v):
    mid = sorted(v)[1]
    w = [x - mid for x in v]
    return tuple(max(0, x) for x in w)


def check_add360_loses_information():
    a, b = (5, 3, 0), (2, 0, 0)
    assert add360(a) == add360(b) == (2, 0, 0)
    assert pure_loser(a) == "B" and pure_loser(b) == "G"


# ---------------------------------------------------------------- the minimal replay (replay3.py)
def replay_tree():
    limbs = {"R": {"A": None, "B": "A", "C": "A", "D": "B", "E": "B", "F": "D", "G": "C", "H": "C"},
             "G": {"A": None, "B": "A", "C": "A", "D": "B", "E": "B", "F": "D", "G": "D", "H": "C", "I": "H"},
             "B": {"A": None, "B": "A", "C": "A", "D": "B", "E": "C", "F": "C", "G": "F"}}
    return {c.lower() + k: (None if p is None else c.lower() + p, c) for c, l in limbs.items() for k, p in l.items()}


def replay_script(T, SUB):
    """Each player cuts their deepest leaf (ties by name) until someone cannot move."""
    def depth(e):
        k = 0
        while T[e][0] is not None:
            e, k = T[e][0], k + 1
        return k
    alive, t, out = frozenset(T), 0, []
    while True:
        c = P[t % 3]
        leaves = [e for e in alive if T[e][1] == c and SUB[e] & alive == {e}]
        if not leaves:
            return out, c
        e = min(leaves, key=lambda e: (-depth(e), e))
        out.append(e)
        alive -= SUB[e]
        t += 1


def check_replay():
    T = replay_tree()
    SUB, losers = make_game(T)
    alive = frozenset(T)
    assert [sum(1 for e in T if T[e][1] == c) for c in P] == [8, 9, 7]
    assert losers(alive, 0) == {"B"}
    script, loser = replay_script(T, SUB)
    assert loser == "B" and len(script) == 23
    # greedy cut at move 4: green cuts gC (3 edges) -> <6,5,6> = -|1, Green then loses
    before = alive - set().union(*[SUB[e] for e in script[:4]])
    assert "gC" in before and len(SUB["gC"]) == 3
    after = before - SUB["gC"]
    assert [sum(1 for x in after if T[x][1] == c) for c in P] == [6, 5, 6]
    assert losers(after, 2) == {"G"}
    return script


if __name__ == "__main__":
    print("replay script:", " ".join(check_replay()))
    for t, mover, e, counts, red in check_main():
        print(f"move {t:2d}  {mover} cuts {e:3s}  counts {counts}  recipe {red}")
    check_zero(); check_kingmaker(); check_equivalence(); check_add360_loses_information()
    print("all checks pass")
