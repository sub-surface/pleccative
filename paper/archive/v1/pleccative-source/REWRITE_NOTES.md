# Rewrite Notes for `pleccative.tex`

Notes compiled from inspecting `pleccative.tex` alongside the Discord discussion (`add360`, Common vs. Ring multiplication, directional comparison operators, and the Hackenbush critique).

---

## 1. Core Framing Shift (`Abstract`, `§1`, `§2`)

Currently, `pleccative.tex` proves in Theorem 2.1 (`thm:nogo`) that **no ring** admits a partition into additively closed sign classes multiplying by a group of odd order, and then presents only three escape hatches:
1. Drop staying on the tripod $\Y$ (**Model I**, $\mathbb{Z}[\omega]$),
2. Drop single-valued addition and $+r + +r = +2r$ (**Model II**, $\mathbb{F}_4 \rtimes \mathbb{R}$),
3. Drop having three signs (**Model III**, $\mathbb{R}((t)) \to \mu_6$).

**What is missing:** relaxing **associativity** (either of addition or of multiplication) so that arithmetic stays *single-valued on the 1D tripod $\Y$* with *closed rays*.

### Additions to `§2` (`sec:nogo`)
- **Document "Common Multiplication" alongside the X-thread quasigroup (`Fig. 2`, `prop:quasigroup`):**
  The paper currently only discusses the no-unit quasigroup $x \circ y = 2 - x - y \pmod 3$. In Discord discussions, people more commonly reach for a unital table ("Common Multiplication"):
  $$(+1)\cdot x = x, \qquad (-1)^2 = +1, \qquad (|1)^2 = +1, \qquad (-1)(|1) = (+1).$$
  This preserves $(-1)^2 = +1$ and symmetry between $-$ and $|$, at the cost of:
  - **Non-associativity:** $((-1)(-1))(|1) = |1 \neq -1 = (-1)((-1)|1)$.
  - **Loss of cancellation/division:** $(-1)\cdot x = +1$ has two solutions ($-1, |1$), while $(-1)\cdot x = |1$ has none.
  - **Failure of distributivity** over `add360`: $(-1)\cdot((-1)\oplus |1) = 0 \neq (+1)\oplus(+1) = +2$.
- **Sharp uniqueness observation for 3-sign multiplication:**
  State explicitly (or prove in 3 lines / verify in `compute.py`) that on $\{+1, -1, |1\}$ with $+1$ as identity and $(-1)^2 = +1$, **no** associative multiplication exists unless $|1$ is an absorbing element ($|1 \cdot x = |1$ for all $x$). Thus $\mu_3$ ("Ring Multiplication / Triplication") is the **unique** associative, commutative, cancellative, symmetric multiplication on three signs.

---

## 2. New Model: The Non-Associative Tripod (`add360` + $\mu_3$)

Add a new model (either as **Model 0 / Model IV** right next to Model I `sec:modelI`, since it is the 1D projection of Model I, and optionally add a panel to `fig_plate.pdf` / `fig_tables.pdf`).

### Definition
Represent elements via non-negative arm coordinates $(p, n, \ell) \in \mathbb{R}_{\ge 0}^3$. Let $S \le M \le L$ be the sorted values of $(p, n, \ell)$:
- **Model I** subtracts $S$ and keeps $(0, M-S, L-S)$ in the 2D Eisenstein plane $\mathbb{Z}[\omega]$ (or $\mathbb{C}$).
- **The `add360` tripod** subtracts $M$ instead, keeping only $(0, 0, L-M)$ on the 1D tripod $\Y$:
  $$\operatorname{add360}(p, n, \ell) = \big(\operatorname{Sign}(\arg\max(p, n, \ell)),\; L - M\big),$$
  with any zero-magnitude tuple identified as $0$.

### Exact Properties to Prove
1. **Closed rays & single-valued on $\Y$:** $+a \oplus +b = +(a+b)$ on each arm, with no 2-colour hybrids and no set-valued explosion (contrast with Model II's $+r \boxplus +r = \{0\} \cup \{y : |y| < r\}$).
2. **Classical on every 2-arm slice & pairwise cancellation:** Whenever one coordinate is $0$, $L-M$ reduces to ordinary real subtraction: $+4 \oplus -5 = -1$, $+4 \oplus |5 = |1$, and $+r \oplus -r = +r \oplus |r = -r \oplus |r = 0$.
   *(Clarifies Lemma 4.1 `lem:pairwise`: pairwise cancellation forces $-1 = |1$ **only** when addition is associative!)*
3. **Colour-singlet shift invariance:** $\operatorname{add360}(p+k, n+k, \ell+k) = \operatorname{add360}(p, n, \ell)$ for all $k$.
4. **Exact distributivity over $\mu_3$:** Ring multiplication by $s \in \mu_3$ with magnitude $r > 0$ acts on $(p, n, \ell)$ by cyclic permutation and scaling by $r$. Since $\operatorname{add360}$ is $S_3$-equivariant and positively homogeneous,
   $$x \cdot (y \oplus z) = (x \cdot y) \oplus (x \cdot z)$$
   holds identically on all of $\Y$.
5. **What breaks:** 3-term additive associativity across all three arms:
   $$((+1) \oplus (-1)) \oplus |1 = 0 \oplus |1 = |1 \;\neq\; +1 = (+1) \oplus ((-1) \oplus |1).$$
   *(Also compare Equation `(1)` `eq:thread` under `add360` + $\mu_3$ versus Model I.)*

---

## 3. New Section / Subsection: Directional Value Comparisons on $\Y$

Address the symmetry problem raised in the community (`|2 ↑ |6`, `2 < 6`, `-2 > -6` vs `|6 ↓ |2`, `6 > 2`, `-6 < -2`):
- On $\mathbb{R}$, "more positive" and "less negative" are identical. On $\Y$, they split into **three directional total preorders** (weak orders), cleanly written with sign subscripts rather than 6 unrelated symbols (`v`, `Λ`, `⟨`, `⟩`):
  $$a >_+ b,\quad a =_+ b,\quad a <_+ b \qquad\text{(and similarly for } -\text{ and } |\text{)},$$
  where $a >_s b \iff b <_s a$ and rotating $+ \to - \to | \to +$ rotates all rules symmetrically.
- **Compare the two natural scoring rules $p_s \colon \Y \to \mathbb{R}$:**
  1. **Arm-only score** $p_s^{\text{arm}}(x) = |x|$ if $\operatorname{sgn}(x)=s$, else $0$:
     Gives $-1 =_+ |1$, $-1 >_- |1$, $|1 >_| -1$, **but** $-2$ and $-6$ tie on *both* $+$ and $|$ despite $-2 \neq -6$, and $-2 >_+ -6$ fails.
  2. **$120^\circ$ projection score** $p_s(x) = e_s \cdot x$ (with $e_+, e_-, e_|$ at $0^\circ, 120^\circ, 240^\circ$, so other arms project with factor $-\tfrac12$):
     - Preserves $-1 =_+ |1$ ($-\tfrac12 = -\tfrac12$), $-1 >_- |1$, and $|1 >_| -1$.
     - Recovers $-2 >_+ -6$ ($-1 > -3$) just like $\mathbb{R}$.
     - Satisfies $p_+ + p_- + p_| = 0$, so **tying on any two axes forces $a = b$**.
     - Shows why `2 < 6`, `-2 > -6`, `|2 ↑ |6` felt broken: the first two used $<_+$ / $>_+$, while the third switched to $<_|$.
     - Note additivity: $p_s$ is linear on Model I ($\mathbb{Z}[\omega] \subset \mathbb{C}$), whereas on $(\Y, \oplus)$ collapsing the middle coordinate $M$ breaks monotonicity across 3-arm additions.

---

## 4. Revisions to `§7` ("A pleccative player") & `§8` (`Open problems`)

- **Rethink / qualify the Hackenbush connection (`§7` lines 404–406, `§8` `doodle_hackenbush.pdf` & `Question 8.2`):**
  - In standard Red-Blue-Green Hackenbush, green edges already denote *impartial* moves (nimbers $\ast, \ast 2, \dots$), which satisfy $\ast + \ast = 0$ (confused with zero), not a closed ray $|1 + |1 = |2$.
  - In 3-player partizan Hackenbush (Cincotti [9], Brown [8]), dropping zero-sum duality introduces coalitions/kingmaking, cyclic turn order, and loss of additive inverses. There is no natural 3-way cancellation $+1 + -1 + |1 = 0$ or $\mu_3$ multiplication.
  - **Recommendation:** Either reframe "A pleccative player" as a *negative* cautionary analogy (explaining why 3-player games do *not* yield a symmetric tripod, expanding the Brown [8] remark) and remove/replace `Question 8.2` (`doodle_hackenbush.pdf`), or replace it with an open question on `add360`-style non-associative near-rings / tripod orderings.
- **Clarify "Triplication" (`Question 8.4`, lines 428–430):**
  Distinguish the two uses of "triplication":
  1. In Discord notation, **Triplication** is often just the name for $\mu_3$ ring multiplication (in contrast to Common Multiplication), because multiplying by $-1$ or $|1$ three times is the identity.
  2. In the original X thread, an undefined 3rd-level/trilinear operation $\Y$ was also floated (the target of `Question 8.4`).

---

## 5. Companion Code & Figure Updates

- `compute.py`:
  - Add exhaustive verification over 3-element commutative unital magmas confirming $\mu_3$ and the absorbing-$|1$ magma are the only associative ones.
  - Add property tests for `add360`: distributivity over $\mu_3$, 2-arm real restriction, shift invariance, and the minimal non-associativity counterexample.
- `figures.py` / `fig_tables.pdf` / `fig_plate.pdf`:
  - Add "Common Multiplication" to `fig_tables.pdf` (comparing quasigroup, Common Multiplication, $\mu_3$, and $\mathbb{F}_4$).
  - Optionally add a diagram comparing the Model I $(L-S, M-S)$ projection vs. `add360` $(L-M)$ projection and the $120^\circ$ directional preorders.
