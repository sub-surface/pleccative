import json, numpy as np
import matplotlib as mpl
mpl.rcParams.update({'font.family': 'serif', 'font.serif': ['cmr10'], 'mathtext.fontset': 'cm',
                     'axes.unicode_minus': False, 'axes.formatter.use_mathtext': True,
                     'font.size': 11, 'axes.linewidth': 0.8, 'savefig.bbox': 'tight'})
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Circle, RegularPolygon
from matplotlib.colors import to_rgb

P, N, L = '#D1453B', '#2B6CD4', '#2E9A4E'      # positive, negative, pleccative
INK, GRID, GOLD = '#222222', '#BBBBBB', '#E3B23C'
COL = {'+': P, '-': N, '|': L}
ang = {'+': np.deg2rad(30), '|': np.deg2rad(270), '-': np.deg2rad(150)}
u = {k: np.array([np.cos(a), np.sin(a)]) for k, a in ang.items()}
SYM = {'+': '+', '-': '-', '|': '|'}
res = json.load(open('/home/claude/pl/results.json'))

def tint(c, f=0.78):
    r = np.array(to_rgb(c)); return tuple(r + (1 - r) * f)

def clean(ax, lim):
    ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_aspect('equal'); ax.axis('off')

# ================================================================ PLATE
fig, axs = plt.subplots(2, 2, figsize=(12.5, 12.5))
plt.subplots_adjust(wspace=0.05, hspace=0.12)

# (a) Y444 / Y555
ax = axs[0, 0]; clean(ax, 6.2)
e8 = {('-', 1), ('+', 1), ('+', 2)} | {('|', k) for k in range(1, 5)}
ax.add_patch(Circle((0, 0), 0.42, color=GOLD, alpha=0.55, zorder=1, lw=0))
for s in '+-|':
    for k in range(1, 6):
        a, b = (k - 1) * u[s], k * u[s]
        ax.plot([a[0], b[0]], [a[1], b[1]], color=INK, lw=1.6 if k < 5 else 1.0,
                ls='-' if k < 5 else (0, (3, 3)), zorder=2)
        if (s, k) in e8:
            ax.add_patch(Circle(b, 0.42, color=GOLD, alpha=0.55, zorder=1, lw=0))
        ax.add_patch(Circle(b, 0.2, facecolor=COL[s] if k < 5 else 'white',
                            edgecolor=COL[s], lw=1.8, zorder=3))
        perp = np.array([-u[s][1], u[s][0]])
        lab = {'+': rf'$+{k}$', '-': rf'$-{k}$', '|': rf'$|{k}$'}[s]
        p = b + 0.52 * perp
        ax.text(*p, lab, ha='center', va='center', fontsize=12, color=INK)
ax.add_patch(Circle((0, 0), 0.2, facecolor=INK, zorder=3))
ax.text(0.42, -0.45, r'$0$', fontsize=12, color=INK)
ax.text(-6.1, -4.6, r'solid nodes: $Y_{444}$ (13 generators)' '\n'
        r'$\Rightarrow\ (\mathbb{M}\times\mathbb{M}){:}2$, the Bimonster' '\n'
        r'gold: $Y_{124}=E_8$' '\n' r'hollow: extension to $Y_{555}$',
        fontsize=11, va='top', color=INK)
ax.set_title(r'(a)  The pleccative line, read as a Coxeter diagram', fontsize=13, pad=6)

# (b) Eisenstein colour plane
ax = axs[0, 1]; clean(ax, 6.6); ax.set_ylim(-8.2, 6.6)
R = 6.2
for s in '+-|':
    e = 6.4 * u[s]
    ax.plot([0, e[0]], [0, e[1]], color=COL[s], lw=3.2, alpha=0.9, zorder=1, solid_capstyle='round')
pts, cols = [], []
for x in range(-10, 11):
    for y in range(-10, 11):
        a, b, c = x, y, 0
        m = min(a, b, c); a, b, c = a - m, b - m, c - m
        pos = a * u['+'] + b * u['|'] + c * u['-']
        if np.hypot(*pos) > R: continue
        if a + b + c == 0:
            col = (0.13, 0.13, 0.13)
        else:
            col = tuple((a * np.array(to_rgb(P)) + b * np.array(to_rgb(L)) + c * np.array(to_rgb(N))) / (a + b + c))
        pts.append(pos); cols.append(col)
pts = np.array(pts)
ax.scatter(pts[:, 0], pts[:, 1], s=34, c=cols, edgecolors='white', linewidths=0.7, zorder=3)
sol = 4 * u['+'] + 5 * u['-']
ax.scatter(*sol, s=190, facecolors='none', edgecolors=INK, lw=1.6, zorder=4)
ax.annotate(r'$x=+4\,-5$' '\n' r'solves $(4-x)\,|\,5=|6$', sol, xytext=(sol[0] - 3.2, sol[1] + 0.6),
            fontsize=11, ha='center', arrowprops=dict(arrowstyle='-', color=INK, lw=0.8))
tri = [u['+'], u['|'], u['-']]
for t in tri:
    ax.scatter(*t, s=110, facecolors='none', edgecolors=INK, lw=1.0, zorder=4)
ax.text(1.3, -1.45, r'$+1\,|1\,-1\,=\,0$' '\n' r'(colour singlet)', fontsize=11, color=INK, bbox=dict(fc='white', ec='none', alpha=0.9, pad=1.5))
for s, lab in [('+', r'$+$'), ('|', r'$|$'), ('-', r'$-$')]:
    p = 6.65 * u[s]; ax.text(*p, lab, fontsize=15, ha='center', va='center', color=INK)
ax.text(-6.5, -6.9, r'$\mathbb{Z}^3/\mathbb{Z}(1,1,1)\ \cong\ \mathbb{Z}[\omega]\ \cong A_2$' '\n'
        r'colour of a point = mixture of its' '\n' r'reduced coordinates $(a,b,c)$, $\min=0$',
        fontsize=11, va='top', color=INK)
ax.set_title(r'(b)  Colour cancellation: the Eisenstein plane', fontsize=13, pad=6)

# (c) six rays
ax = axs[1, 0]; clean(ax, 6.2); ax.set_ylim(-7.6, 6.2)
hexpts = []
labs = {'+': r'$a\,t^{3j}$', '|': r'$a\,t^{3j+1}$', '-': r'$a\,t^{3j+2}$'}
for s in '+|-':
    e = 4.6 * u[s]; f = -4.6 * u[s]
    ax.plot([0, e[0]], [0, e[1]], color=COL[s], lw=3.0, solid_capstyle='round', zorder=2)
    ax.plot([0, f[0]], [0, f[1]], color=COL[s], lw=2.2, ls=(0, (4, 3)), zorder=2)
    ax.add_patch(Circle(e, 0.17, color=COL[s], zorder=3))
    ax.add_patch(Circle(f, 0.17, facecolor='white', edgecolor=COL[s], lw=1.8, zorder=3))
    ax.text(*(5.45 * u[s]), labs[s], fontsize=13, ha='center', va='center', color=INK)
    nl = {'+': r'$-a\,t^{3j}$', '|': r'$-a\,t^{3j+1}$', '-': r'$-a\,t^{3j+2}$'}[s]
    ax.text(*(-5.75 * u[s]), nl, fontsize=13, ha='center', va='center', color=INK)
ax.add_patch(RegularPolygon((0, 0), 6, radius=4.6, orientation=0, fill=False, ec=GRID, lw=0.8, ls=':'))
ax.text(0, 0.0, r'$\sigma$', fontsize=16, ha='center', va='center',
        bbox=dict(boxstyle='circle,pad=0.3', fc='white', ec=INK, lw=0.8))
ax.text(-6.1, -6.0, r'$\sigma(a\,t^k+\cdots)=\mathrm{sgn}(a)\,\omega^{k}\in\mu_6$' '\n'
        r'$\ker\sigma$ is closed under $+$ and $\times$' '\n'
        r'solid: the $Y$ $(a>0)$;  dashed: its negative', fontsize=11, va='top', color=INK)
ax.set_title(r'(c)  Six rays: a signature of $\mathbb{R}((t))$ onto $\mu_6$', fontsize=13, pad=6)

# (d) tropical tripod hyperfield
ax = axs[1, 1]; clean(ax, 6.2); ax.set_ylim(-7.6, 6.2)
for s in '+-|':
    e = 4.8 * u[s]
    ax.plot([0, e[0]], [0, e[1]], color=INK, lw=1.2, zorder=2)
    for k in range(1, 5):
        p = k * u[s]; perp = np.array([-u[s][1], u[s][0]]) * 0.12
        ax.plot([p[0] - perp[0], p[0] + perp[0]], [p[1] - perp[1], p[1] + perp[1]], color=INK, lw=1)
    ax.text(*(5.3 * u[s]), {'+': r'$+$', '-': r'$-$', '|': r'$|$'}[s], fontsize=15, ha='center', va='center')
# ball B(1.5): x ⊞ x for x = +1.5
for s in '+-|':
    e = 1.5 * u[s]
    ax.plot([0, e[0]], [0, e[1]], color=GOLD, lw=9, alpha=0.6, solid_capstyle='butt', zorder=1)
x15 = 1.5 * u['+']
ax.add_patch(Circle(x15, 0.14, facecolor='white', edgecolor=P, lw=2, zorder=4))
ax.annotate(r'$(+1.5)\boxplus(+1.5)=\{0\}\cup\{\,y:|y|<1.5\,\}$', x15, xytext=(3.0, -2.6), fontsize=11,
            ha='center', arrowprops=dict(arrowstyle='-', color=INK, lw=0.8))
# +3 ⊞ |3 = -3
a3, b3, c3 = 3 * u['+'], 3 * u['|'], 3 * u['-']
ax.add_patch(Circle(a3, 0.16, color=P, zorder=4)); ax.add_patch(Circle(b3, 0.16, color=L, zorder=4))
ax.add_patch(Circle(c3, 0.22, color=N, zorder=4))
for src in (a3, b3):
    ax.add_patch(FancyArrowPatch(src, c3, connectionstyle='arc3,rad=0.25', arrowstyle='-|>',
                                 mutation_scale=14, color=INK, lw=1.1, zorder=3,
                                 shrinkA=6, shrinkB=9))
ax.text(-6.0, 4.3, r'$(+3)\boxplus(|3)=-3$', fontsize=12)
ax.text(-6.1, -5.3, r'$|x|>|y|\ \Rightarrow\ x\boxplus y=\{x\}$' '\n'
        r'$(+r)\boxplus(|r)=-r,\ \ (|r)\boxplus(-r)=+r,\ \ (-r)\boxplus(+r)=|r$' '\n'
        r'$x\boxplus x=\{0\}\cup\{\,y:|y|<|x|\,\}$' '\n'
        r'$=\ \mathbb{F}_4((t^{\mathbb{R}}))\,/\,(1+\mathfrak{m})$', fontsize=11, va='top')
ax.set_title(r'(d)  The tripod as a hyperfield $\mathbb{F}_4\rtimes\mathbb{R}$', fontsize=13, pad=6)
fig.savefig('/home/claude/pl/fig_plate.pdf'); fig.savefig('/home/claude/pl/fig_plate.png', dpi=110)

# ================================================================ Cayley tables
def table(ax, rows, cols, M, title):
    nR, nC = len(rows), len(cols)
    for i in range(nR):
        for j in range(nC):
            v = M[i][j]
            fc = tint(COL[v]) if v in COL else '#E6E6E6'
            ax.add_patch(plt.Rectangle((j, nR - 1 - i), 1, 1, fc=fc, ec='white', lw=2))
            ax.text(j + 0.5, nR - 1 - i + 0.5, rf'${v}$', ha='center', va='center', fontsize=15, color=INK)
    for j, c in enumerate(cols):
        ax.text(j + 0.5, nR + 0.3, rf'${c}$', ha='center', va='center', fontsize=14)
    for i, r in enumerate(rows):
        ax.text(-0.3, nR - 1 - i + 0.5, rf'${r}$', ha='center', va='center', fontsize=14)
    ax.set_xlim(-0.6, nC); ax.set_ylim(0, nR + 0.6); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(title, fontsize=12, pad=4)

fig, axs = plt.subplots(1, 3, figsize=(12, 4.1))
S = ['+', '-', '|']
snow = [['|', '-', '+'], ['-', '+', '|'], ['+', '|', '-']]
z = {'+': 0, '|': 1, '-': 2}; zi = {v: k for k, v in z.items()}
mu3 = [[zi[(z[a] + z[b]) % 3] for b in S] for a in S]
F4 = ['0', '+', '|', '-']; f4i = {'0': None, '+': 0, '|': 1, '-': 2}
def f4add(a, b):
    if a == '0': return b
    if b == '0': return a
    if a == b: return '0'
    return [s for s in '+|-' if s not in (a, b)][0]
f4 = [[f4add(a, b) for b in F4] for a in F4]
table(axs[0], S, S, snow, r'(i) the thread: $x\circ y=2-x-y$ in $\mathbb{Z}/3$')
table(axs[1], S, S, mu3, r'(ii) the group $\mu_3$ (models I, II)')
table(axs[2], F4, F4, f4, r'(iii) addition of signs in $\mathbb{F}_4$')
fig.savefig('/home/claude/pl/fig_tables.pdf')

# ================================================================ hyperfield counts + Krasner
counts = {int(k): v for k, v in res['counts'].items()}
try:
    import re
    t = open('/home/claude/pl/n6.out').read()
    m = re.search(r'n=6: (\d+) (\d+)', t)
    if m: counts[6] = [int(m.group(1)), int(m.group(2))]
except Exception:
    pass
fig, axs = plt.subplots(1, 2, figsize=(12, 4.2), gridspec_kw=dict(width_ratios=[1, 1.35]))
ax = axs[0]
ns = sorted(counts)
w = 0.38
b1 = ax.bar(np.array(ns) - w / 2 - 0.01, [counts[n][0] for n in ns], w, color='#9DB8E8', label='labelled structures')
b2 = ax.bar(np.array(ns) + w / 2 + 0.01, [counts[n][1] for n in ns], w, color=N, label='up to isomorphism')
for bars in (b1, b2):
    for r in bars:
        ax.text(r.get_x() + r.get_width() / 2, r.get_height() * 1.12, f'{int(r.get_height())}', ha='center', fontsize=9, color=INK)
ax.set_xticks(ns); ax.set_xticklabels([rf'$\mu_{n}$' for n in ns])
ax.set_ylabel('number of hyperfields'); ax.set_yscale('log'); ax.set_ylim(1, 1500)
ax.spines[['top', 'right']].set_visible(False); ax.yaxis.grid(True, color='#EEEEEE'); ax.set_axisbelow(True)
ax.legend(frameon=False, loc='upper left')
ax.set_title(r'Hyperfields $H$ with $H^\times\cong\mu_n$ (exhaustive search)', fontsize=12)

ax = axs[1]
kr = res['krasner']
qs = [k[0] for k in kr]; cl = [k[1] for k in kr]
ax.scatter(qs, cl, s=46, color=L, edgecolors='white', linewidths=0.8, zorder=3)
ax.set_xscale('log')
ax.set_yticks(range(7))
desc = res['mu3_classes']
ylabels = [rf'$\#{i}$' for i in range(7)]
ax.set_yticklabels(ylabels)
ax.set_ylim(-0.6, 6.6)
for q, c in zip(qs, cl):
    if q in (4, 7, 13, 16, 19):
        ax.annotate(rf'$\mathbb{{F}}_{{{q}}}$', (q, c), xytext=(6, -12 if c == 6 else 6), textcoords='offset points', fontsize=10)
for c in (2, 3, 5):
    ax.text(5.0, c, 'not realised for $q\\leq 256$', fontsize=9, color='#777777', va='center')
ax.set_xlabel(r'$q$ (with $q\equiv 1\ (\mathrm{mod}\ 3)$)')
ax.set_ylabel(r'class of $\mathbb{F}_q/(\mathbb{F}_q^{\times})^3$')
ax.spines[['top', 'right']].set_visible(False); ax.yaxis.grid(True, color='#EEEEEE'); ax.set_axisbelow(True)
ax.set_title(r'Which pleccative sign hyperfields are Krasner quotients $\mathbb{F}_q/G$?', fontsize=12)
fig.tight_layout()
fig.savefig('/home/claude/pl/fig_hyper.pdf')

# ================================================================ Coxeter Y_pqr
cox = res['coxeter_min_eig']
fig, ax = plt.subplots(figsize=(8.5, 4.6))
xs, ys, cs = [], [], []
for k, v in cox.items():
    p, q, r = map(int, k)
    s = 1 / (p + 1) + 1 / (q + 1) + 1 / (r + 1)
    xs.append(s); ys.append(v)
    cs.append(P if abs(v) < 1e-9 else (L if v > 0 else N))
ax.axhline(0, color=GRID, lw=0.8); ax.axvline(1, color=GRID, lw=0.8)
ax.scatter(xs, ys, s=22, c=cs, edgecolors='white', linewidths=0.5, zorder=3)
names = {'122': r'$E_6$', '123': r'$E_7$', '124': r'$E_8$', '222': r'$\tilde E_6,\tilde E_7,\tilde E_8$',
         '444': r'$Y_{444}$', '555': r'$Y_{555}$', '111': r'$D_4$'}
off = {'122': (6, 4), '123': (-4, 8), '124': (7, -4), '222': (-80, 8),
       '444': (-6, 10), '555': (-4, -16), '111': (-22, 2)}
for k, lab in names.items():
    p, q, r = map(int, k)
    s = 1 / (p + 1) + 1 / (q + 1) + 1 / (r + 1)
    ax.annotate(lab, (s, cox[k]), xytext=off[k], textcoords='offset points', fontsize=11)
from matplotlib.lines import Line2D
ax.legend(handles=[Line2D([], [], marker='o', ls='', color=c, label=l) for c, l in
                   [(L, 'finite (spherical)'), (P, 'affine'), (N, 'hyperbolic / indefinite')]],
          frameon=False, loc='lower right')
ax.set_xlabel(r'$\frac{1}{p+1}+\frac{1}{q+1}+\frac{1}{r+1}$')
ax.set_ylabel(r'least eigenvalue of $2I-A(Y_{pqr})$')
ax.spines[['top', 'right']].set_visible(False)
ax.set_title(r'Truncations of the pleccative line, $1\leq p\leq q\leq r\leq 8$', fontsize=12)
fig.savefig('/home/claude/pl/fig_coxeter.pdf')
print('figures done', counts)
