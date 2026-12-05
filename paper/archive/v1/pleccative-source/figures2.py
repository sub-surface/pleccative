import numpy as np, matplotlib as mpl
mpl.rcParams.update({'font.family': 'serif', 'font.serif': ['cmr10'], 'mathtext.fontset': 'cm',
                     'axes.unicode_minus': False, 'axes.formatter.use_mathtext': True,
                     'font.size': 11, 'savefig.bbox': 'tight'})
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgb
from matplotlib.patches import Circle, Polygon, FancyArrowPatch

P, N, L = '#D1453B', '#2B6CD4', '#2E9A4E'; INK, GRID, GOLD = '#222222', '#BBBBBB', '#E3B23C'
COL = {'+': P, '-': N, '|': L}
ang = {'+': np.deg2rad(30), '|': np.deg2rad(270), '-': np.deg2rad(150)}
u = {k: np.array([np.cos(a), np.sin(a)]) for k, a in ang.items()}
D = '/home/claude/pl/'

def reduce(x, y):            # z = x + y*w  ->  reduced (a,b,c) for (+, |, -)
    a, b, c = x, y, 0; m = min(a, b, c); return a - m, b - m, c - m
def pos(a, b, c): return a * u['+'] + b * u['|'] + c * u['-']
def mix(a, b, c):
    s = a + b + c
    if s == 0: return (0.13, 0.13, 0.13)
    return tuple((a * np.array(to_rgb(P)) + b * np.array(to_rgb(L)) + c * np.array(to_rgb(N))) / s)
def clean(ax, lim): ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_aspect('equal'); ax.axis('off')
def rays(ax, R, lw=2.6, alpha=0.9):
    for s in '+-|':
        e = R * u[s]; ax.plot([0, e[0]], [0, e[1]], color=COL[s], lw=lw, alpha=alpha, zorder=1, solid_capstyle='round')

# ---------------------------------------------------------------- primes & confinement
def norm(x, y): return x * x - x * y + y * y
def isprime(n):
    if n < 2: return False
    return all(n % d for d in range(2, int(n ** 0.5) + 1))
def eis_prime(x, y):
    n = norm(x, y)
    if isprime(n): return True
    # unit * rational prime q = 2 mod 3: then n = q^2 and z/q is a unit
    r = int(round(n ** 0.5))
    if r * r == n and isprime(r) and r % 3 == 2:
        return (x % r == 0 and y % r == 0)
    return False

fig, axs = plt.subplots(1, 2, figsize=(12.5, 6.4))
R = 7.3
ax = axs[0]; clean(ax, 7.6); ax.set_ylim(-10, 7.6); rays(ax, 7.4)
for x in range(-12, 13):
    for y in range(-12, 13):
        a, b, c = reduce(x, y); p = pos(a, b, c)
        if np.hypot(*p) > R: continue
        tri = (a + b + c) % 3
        if tri == 0:
            ax.scatter(*p, s=30, color=mix(a, b, c), edgecolors='white', lw=0.6, zorder=3)
        else:
            ax.scatter(*p, s=16, facecolors='white', edgecolors=mix(a, b, c), lw=0.9, zorder=3)
for t in (u['+'], u['|'], u['-']):
    pass
ax.add_patch(Polygon([u['+'], u['|'], u['-']], closed=True, fill=False, ec=INK, lw=0.9, ls=':', zorder=2))
ax.text(-7.3, -7.9, r'filled: triality $a+b+c\equiv0 \ (\mathrm{mod}\ 3)$' '\n'
        r'$=$ multiples of $\sqrt{-3}\sim 1-\omega=\,$' + r'$+2\,-1$' '\n'
        r'hollow: cannot be observed alone', fontsize=11, va='top')
ax.set_title(r'(a)  Confinement in Model I: the root lattice inside $\mathbb{Z}[\omega]$', fontsize=12)

ax = axs[1]; clean(ax, 7.6); ax.set_ylim(-10, 7.6); rays(ax, 7.4, lw=1.4, alpha=0.5)
for x in range(-12, 13):
    for y in range(-12, 13):
        a, b, c = reduce(x, y); p = pos(a, b, c)
        if np.hypot(*p) > R or (a + b + c) == 0: continue
        on_tripod = sum(v > 0 for v in (a, b, c)) == 1
        if eis_prime(x, y):
            ax.scatter(*p, s=46 if on_tripod else 30, color=mix(a, b, c), edgecolors=INK if on_tripod else 'white',
                       lw=1.2 if on_tripod else 0.5, zorder=3)
        else:
            ax.scatter(*p, s=3, color=GRID, zorder=2)
ax.text(-7.3, -7.9, r'Eisenstein primes, coloured by colour content' '\n'
        r'ringed: primes on the tripod $=$ magnitude $q\equiv2\ (\mathrm{mod}\ 3)$' '\n'
        r'$+7=(+3\,|1)(+3\,-1)$,   $+3=(+2\,-1)(+2\,|1)$', fontsize=11, va='top')
ax.set_title(r'(b)  Pleccative primes', fontsize=12)
fig.savefig(D + 'fig_primes.pdf')

# ---------------------------------------------------------------- spider walk
rng = np.random.default_rng(7)
def spider_walk(T):
    arm = np.empty(T, dtype=np.int8); r = np.empty(T, dtype=np.int32)
    a, d = -1, 0
    for t in range(T):
        if d == 0:
            a = rng.integers(3); d = 1
        else:
            d += 1 if rng.random() < 0.5 else -1
        arm[t] = a if d > 0 else -1; r[t] = d
    return arm, r
def occupation(T, n):
    out = np.empty(n)
    for i in range(n):
        steps = rng.choice([-1, 1], size=T)
        # reflected walk via excursions of |S|: simulate S, assign arms per excursion
        S = np.cumsum(steps); Z = np.abs(S)
        zeros = np.flatnonzero(Z == 0)
        bounds = np.concatenate(([0], zeros + 1, [T]))
        arms = rng.integers(3, size=len(bounds) - 1)
        lens = np.diff(bounds)
        out[i] = lens[arms == 1].sum() / T   # arm 1 = pleccative
    return out

fig, axs = plt.subplots(1, 2, figsize=(12.5, 4.2), gridspec_kw=dict(width_ratios=[1.5, 1]))
ax = axs[0]
arm, r = spider_walk(4000)
cols = [P, L, N]; names = ['positive', 'pleccative', 'negative']
t = np.arange(len(r))
for k in range(3):
    m = arm == k
    ax.scatter(t[m], r[m], s=1.2, color=cols[k], label=names[k])
ax.set_xlabel('step'); ax.set_ylabel(r'distance from $0$ along the current arm')
ax.spines[['top', 'right']].set_visible(False)
ax.legend(frameon=False, markerscale=8, loc='upper left')
ax.set_title(r'(a)  A drunk on the pleccative line: simple random walk on $\mathsf{Y}_{\mathbb{Z}}$', fontsize=12)

ax = axs[1]
occ = occupation(20000, 4000)
ax.hist(occ, bins=40, range=(0, 1), density=True, color=tuple(np.array(to_rgb(L)) * 0.35 + 0.65), edgecolor='white', lw=0.6,
        label='simulation ($4000$ walks)')
x = np.linspace(0.002, 0.998, 400); p, q = 1 / 3, 2 / 3
f = (1 / np.pi) * p * q / (np.sqrt(x * (1 - x)) * (q * q * x + p * p * (1 - x)))
ax.plot(x, f, color=L, lw=2, label=r'Lamperti law, $\alpha=1/2,\ p=1/3$')
ax.set_ylim(0, 6); ax.set_xlabel('fraction of time spent on the pleccative arm')
ax.set_ylabel('density'); ax.spines[['top', 'right']].set_visible(False)
ax.legend(frameon=False, fontsize=9.5)
ax.set_title(r'(b)  Occupation of the pleccative arm', fontsize=12)
fig.tight_layout(); fig.savefig(D + 'fig_spider.pdf')
print('mean occupation', occ.mean())

# ---------------------------------------------------------------- doodles (sketch style)
def doodle(figsize):
    with plt.xkcd(scale=0.6, length=120, randomness=1.6):
        fig, ax = plt.subplots(figsize=figsize)
    mpl.rcParams['path.effects'] = []
    return fig, ax

def sketch(ax):
    for art in ax.lines + ax.patches:
        art.set_sketch_params(0.6, 120, 1.6)

# d1: the six units
fig, ax = plt.subplots(figsize=(3.6, 3.6)); clean(ax, 2.1)
units = [((1, 0, 0), r'$+1$'), ((1, 1, 0), r'$+1\,|1$'), ((0, 1, 0), r'$|1$'), ((0, 1, 1), r'$|1\,-1$'),
         ((0, 0, 1), r'$-1$'), ((1, 0, 1), r'$+1\,-1$')]
# order by multiplication by u=1+w: 1 -> 1+w -> w ... use ring order: powers of (1+w)
order = [(1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 1, 1), (0, 0, 1), (1, 0, 1)]
lab = dict(units)
pts = [pos(*o) / np.linalg.norm(pos(*o)) * 1.25 for o in order]
for i, (o, pnt) in enumerate(zip(order, pts)):
    ax.add_patch(Circle(pnt, 0.13, color=mix(*o), zorder=3))
    ax.text(*(pnt * 1.42), lab[o], ha='center', va='center', fontsize=11)
    nxt = pts[(i + 1) % 6]
    ar = FancyArrowPatch(pnt, nxt, connectionstyle='arc3,rad=-0.25', arrowstyle='-|>', mutation_scale=9,
                         color='#666666', lw=0.9, shrinkA=7, shrinkB=7)
    ax.add_patch(ar)
ax.text(0, 0.05, r'$\times(+1\,|1)$', ha='center', va='center', fontsize=10, color='#555555')
ax.text(0, -0.32, 'a full turn is $+1$', ha='center', fontsize=8.5, color='#555555')
sketch(ax)
fig.savefig(D + 'doodle_units.pdf')

# d2: triangle-shaped balls of the colour norm
fig, ax = plt.subplots(figsize=(3.6, 3.6)); clean(ax, 3.4)
rays(ax, 3.3, lw=1.6, alpha=0.6)
for n in (1, 2, 3):
    tri = [n * u['+'], n * u['|'], n * u['-']]
    ax.add_patch(Polygon(tri, closed=True, fill=False, ec=INK, lw=1.0, alpha=0.5 + 0.15 * (3 - n)))
mp = pos(0, 1, 1)
ax.add_patch(Circle(u['+'], 0.1, color=P, zorder=4)); ax.add_patch(Circle(mp, 0.1, color=mix(0, 1, 1), zorder=4))
ax.annotate(r'$\Vert{+1}\Vert=1$', u['+'], xytext=(1.2, 1.6), fontsize=10,
            arrowprops=dict(arrowstyle='-', lw=0.7, color='#555555'))
ax.annotate(r'$\Vert{-(+1)}\Vert=\Vert|1\,-1\Vert=2$', mp, xytext=(-3.3, -2.9), fontsize=10,
            arrowprops=dict(arrowstyle='-', lw=0.7, color='#555555'))
sketch(ax); fig.savefig(D + 'doodle_balls.pdf')

# d3: hadrons
fig, ax = plt.subplots(figsize=(4.4, 2.4)); ax.set_xlim(-0.2, 6.4); ax.set_ylim(-0.6, 2.2); ax.set_aspect('equal'); ax.axis('off')
c0 = np.array([1.2, 0.85])
qs = [(c0 + 0.6 * u['+'], '+'), (c0 + 0.6 * u['|'], '|'), (c0 + 0.6 * u['-'], '-')]
ax.add_patch(Circle(c0, 0.95, fill=False, ec='#777777', lw=1.0, ls='--'))
for i in range(3):
    a, b = qs[i][0], qs[(i + 1) % 3][0]; ax.plot([a[0], b[0]], [a[1], b[1]], color='#999999', lw=1.2)
for pnt, s in qs:
    ax.add_patch(Circle(pnt, 0.2, color=COL[s], zorder=3))
ax.text(c0[0], -0.45, r'baryon $+1\,|1\,-1=0$', ha='center', fontsize=10)
m0 = np.array([4.6, 0.85])
ax.add_patch(Circle(m0, 0.95, fill=False, ec='#777777', lw=1.0, ls='--'))
qa, qb = m0 + np.array([-0.45, 0]), m0 + np.array([0.45, 0])
ax.plot([qa[0], qb[0]], [qa[1], qb[1]], color='#999999', lw=1.2)
ax.add_patch(Circle(qa, 0.2, color=P, zorder=3))
ax.add_patch(Circle(qb, 0.2, color=mix(0, 1, 1), zorder=3))
ax.text(m0[0], -0.45, r'meson $(+1)\,+\,(|1\,-1)$', ha='center', fontsize=10)
sketch(ax); fig.savefig(D + 'doodle_hadrons.pdf')

# d4: three-player hackenbush doodle
fig, ax = plt.subplots(figsize=(3.8, 3.0)); ax.set_xlim(-0.3, 4.3); ax.set_ylim(-0.4, 3.3); ax.set_aspect('equal'); ax.axis('off')
ax.plot([-0.2, 4.2], [0, 0], color='#555555', lw=2.2)
for xg in np.linspace(-0.1, 4.0, 18):
    ax.plot([xg, xg - 0.15], [0, -0.18], color='#999999', lw=0.7)
E = [((0.8, 0), (0.8, 1), P), ((0.8, 1), (0.3, 1.8), L), ((0.8, 1), (1.3, 1.9), N), ((1.3, 1.9), (1.5, 2.8), P),
     ((3.0, 0), (3.0, 0.9), L), ((3.0, 0.9), (3.0, 1.8), L), ((3.0, 1.8), (2.5, 2.6), N), ((3.0, 1.8), (3.6, 2.5), P),
     ((2.2, 0), (2.4, 1.0), N)]
for a, b, c in E:
    ax.plot([a[0], b[0]], [a[1], b[1]], color=c, lw=3, solid_capstyle='round')
    ax.add_patch(Circle(b, 0.07, color=INK, zorder=3))
ax.text(2.0, 3.05, r'whose move is it?', ha='center', fontsize=10, color='#444444')
sketch(ax); fig.savefig(D + 'doodle_hackenbush.pdf')

# d5: the two spiders
fig, ax = plt.subplots(figsize=(3.2, 3.2)); clean(ax, 2.6)
rays(ax, 2.4, lw=2.4)
body = Circle((0, 0), 0.28, color=INK, zorder=4); ax.add_patch(body)
ax.add_patch(Circle((0, 0.38), 0.16, color=INK, zorder=4))
for k in range(8):
    th = np.deg2rad(20 + 40 * k if k < 4 else 200 + 40 * (k - 4))
    side = 1 if k < 4 else -1
    a = np.array([0, 0]); m = np.array([0.55 * side, 0.15 * (k % 4) - 0.15]); e = m + np.array([0.3 * side, -0.35])
    ax.plot([a[0], m[0], e[0]], [a[1], m[1], e[1]], color=INK, lw=1.3, zorder=3)
ax.text(0, -2.55, r"Walsh's spider and Conway's spider" '\n' r'live on the same $\mathsf{Y}$', ha='center', fontsize=9.5, color='#444444')
sketch(ax); fig.savefig(D + 'doodle_spider.pdf')
print('done')
