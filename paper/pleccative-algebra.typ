// =====================================================================================================
//  Numbers with three signs: arithmetic, flat algebra and abstract structure.
//  A restructured edition of paper/triaxial.typ, with new results. It does not replace that file: the
//  certificate and the site depend on it.
//
//  #st(...) follows each theorem-like statement and records how it is established:
//    c: "names"   proved by the community in lean/Triaxial.lean (dagger)
//    b: "names"   proved for this edition in lean/Beyond.lean (double dagger)
//    new: true    not in triaxial.typ (star)
//    old: "3.9"   its number in triaxial.typ
//  Appendix A is generated from these records.
//
//  Compile:  typst compile paper/pleccative-algebra.typ out.pdf        (from the repo root)
// =====================================================================================================
#import "lib/triaxial-paper.typ": *
#show: paper.with(title: "Numbers with three signs")
#set document(author: "Claude (Anthropic), after the work of the |Pleccation Hub community")

// ------------------------------------------------------------------------------- status of a statement
#let st(new: false, c: "", b: "", old: "", note: []) = [#metadata((new: new, c: c, b: b, old: old, note: note)) <st>]
#let status-of(fig) = {
  let me = fig.location()
  let ms = query(selector(<st>).after(me))
  if ms.len() == 0 { return none }
  let nxt = query(figure.where(kind: "thm").after(me)).filter(f => f.location() != me)
  if nxt.len() == 0 or pos-before(ms.first().location().position(), nxt.first().location().position()) { ms.first().value } else { none }
}
#let marks(s) = if s != none {
  if s.c != "" { super(text(fill: luma(70), sym.dagger)) }
  if s.b != "" { super(text(fill: luma(70), sym.dagger.double)) }
  if s.new { h(0.15em); text(size: 0.8em, fill: rgb("#B26B00"), sym.star.filled) }
}
#show figure.where(kind: "thm"): it => block(width: 100%, above: 1.15em, below: 1.15em, breakable: false, align(left, {
  strong[#it.supplement #it.counter.display(thm-numbering)]
  if it.caption != none [ (#it.caption.body)]
  context marks(status-of(it))
  strong[.]
  h(0.4em)
  it.body
}))

#let ww = $omega$
#let TT = $T^times$
#let inf3 = $ZZ(3^infinity)$
#let Aut = math.op("Aut")
#let KK = math.op("K")
#let eqn(body) = math.equation(block: true, numbering: "(1)", body)
#let wreath = math.class("binary", sym.wreath)

// ---------------------------------------------------------------------------------------------- title
#align(center, {
  text(size: 22pt, weight: "bold")[Numbers with three signs]
  v(0.2em)
  text(size: 13pt)[Arithmetic, flat algebra and abstract structure of the pleccatives]
  v(0.8em)
  text(size: 11pt)[After the work of the |Pleccation Hub community]
  v(0.1em)
  text(size: 9.5pt, fill: luma(90))[A restructured edition of _Triaxial arithmetic_ (edited by Leon) \ Restructuring, and the results marked #text(fill: rgb("#B26B00"), sym.star.filled), by Claude (Anthropic) \ December 2026]
})
#v(1em)
#block(inset: (x: 2.2em))[
  #set par(first-line-indent: 0em)
  #text(size: 10pt)[
    *Abstract.* A triaxial number, or pleccative, is $0$ or a positive magnitude with one of three signs. Two such numbers are added by the rule for real numbers of opposite sign, the larger prevailing by the difference, and multiplied by adding signs in $ZZ_3$ and multiplying magnitudes. The addition is commutative but not associative. We first reorganise the known theory around one picture: the numbers form the set $T = {z in CC : z^3 >= 0}$, multiplication is complex multiplication, and addition is complex addition followed by a _fold_ $CC -> T$, which we show is unique. We then prove the following. (1) Every map from this addition to a semigroup is constant for real magnitudes, and for whole-number magnitudes it factors through parity. (2) No continuous associative operation on three or more rays has the branch point as its identity. (3) Maps that preserve the addition are relabellings of rays with a change of scale. The community proved this for maps of one system to itself; we extend it to maps between systems and deduce that there are twelve sign tables of distributive multiplications on $T$, and only one associative multiplication up to isomorphism. (4) Order-independent ("flat") polynomial equations are always solvable exactly when the group of signs is divisible, so adjoining all $3^k$-th roots of the signs gives the smallest system in which algebra works. (5) The conjecture that a flat polynomial of degree $n$ on $N$ rays has at most $(N - 1) n$ nonzero zeros is false for every $N >= 3$. For three rays the maximum is at most $4n - 6$ when $n >= 4$, with equality for $n = 4, 5, 6$. (6) Linear algebra over $T$ collapses to permutations with signs. Its K-theory is therefore the stable homotopy of $B ZZ_3$, and for the full tower of signs, after completing at $3$ and inverting the Bott class, it becomes complex K-theory, with the symmetries of the signs acting as Adams operations. The main theorems behind (1) to (4), and the failure of the conjecture in (5) for three rays, are checked in Lean 4. The count of sign tables, the minimality of the tower and everything else are proved in the text only.
  ]
]
#v(0.5em)
#outline(depth: 1, title: [Contents])

// =====================================================================================================
= Introduction <intro>

Every nonzero real number has a sign and a magnitude, and there are two signs. In December 2026 the |Pleccation Hub community asked what happens with three, and in a few weeks worked out a detailed theory @otoor @ellie @book. A number is a point on one of three rays that meet at $0$. To add two numbers on the same ray, add their magnitudes; on different rays, the larger prevails, reduced by the smaller. To multiply, add the signs modulo $3$ and multiply the magnitudes.

The first surprise is that $+1$ has two opposites, $-1$ and $|1$, since both cancel it. So brackets matter:
$ (+1 cm |1) cm -1 = -1, quad "but" quad +1 cm (|1 cm -1) = +1. $
Everything below is about what remains of algebra once this is accepted, and why it could not have been avoided.

== What changes when a third sign is added

#figure(
  {
    set text(size: 0.84em)
    set par(justify: false)
    table(
      columns: (1.05fr, 1.25fr, 1.6fr, auto), align: (left, left, left, center), inset: 5pt, stroke: 0.5pt + luma(180),
      table.header([], [*two signs: the real line*], [*three signs: the tripod $T$*], [*where*]),
      [opposites of $a eq.not 0$], [one], [two], [@tripod],
      [brackets in $a + b + c$], [never matter], [matter unless the middle number outweighs the other two together (three rays)], [@sums],
      [adding $n$ numbers at once], [one natural way], [at least two: the flat sum and the mean], [@sums],
      [maps from addition to a group], [many, such as $exp$], [only the constant map], [@obstructions],
      [additive maps to itself], [scalings, and wild ones], [scalings and relabellings, nothing else], [@rigidity],
      [polynomial equations], [solvable after one extension, to $CC$], [solvable over the whole $3$-tower, and at no finite level], [@fta],
      [zeros of a degree-$n$ polynomial], [at most $n$], [up to $4n - 6$ for $n = 4, 5, 6$; at most $4n - 6$ for all $n >= 4$], [@zeros],
      [invertible matrices], [$G L_n (RR)$], [signed permutations with scales], [@linear],
    )
  },
  kind: table,
  caption: [The real line and the tripod compared.],
) <tab-compare>

The unifying picture is old and simple. Put the three rays in the complex plane, at $1$, $ww$ and $ww^2$ with $ww = e^(2 pi i slash 3)$. The tripod is then closed under multiplication, and fusion is multiplication of complex numbers. It is not closed under addition, but there is exactly one way to _fold_ the plane onto the tripod that turns complex addition into combination (@thm-fold). Several results of the original paper, among them the damped wave of the exponential series and the description of flat polynomials, become one-line consequences.

== How each statement is established <status>

#block(inset: (left: 1em))[
  #set par(first-line-indent: 0em)
  - #super(sym.dagger) proved by the community in Lean 4 @lean4 @mathlib, in `lean/Triaxial.lean` or `lean/Hedgehog.lean`;
  - #super(sym.dagger.double) proved in Lean 4 for this edition, in `lean/Beyond.lean`;
  - #text(fill: rgb("#B26B00"), sym.star.filled) not in the original paper;
  - no dagger: proved in the text only. Where a proof rests on cited theorems or on a computation, the text says so.
]
#v(0.3em)
A dagger can cover only part of a statement. The remarks in Appendix A say which part.
#v(0.3em)

Appendix A lists every statement with its status, its Lean names and its number in the original. Appendix B lists the corrections to the original and says where the material not repeated here can be found. All three Lean files compile with no `sorry` and use only Lean's three standard axioms.

== Related work

A system with any number of signs and with this addition appears as the _multisign algebra_ of Aliaga-Rojas, Landero-Sepúlveda and Inostroza-Ponta @multisign. They count additive inverses and describe the multiplicative group, and a sequel studies dot products @multisigndot. A recent system of Kim @threesign also has three signs, but its third sign absorbs the others, so it is different. Rays glued at a point are the _hedgehog_ of general topology @engelking and the _metric spider_ of probability, where the behaviour of means has been studied in detail @basrak @sticky. The zero set of the flat sum is a tropical line @tropical. Matrices with one nonzero entry per row, over a group of roots of unity with a zero added, are the linear algebra of the "field with one element" and its extensions @f1land @chulorscheid; @linear shows that this structure is forced by the addition of $T$.

// =====================================================================================================
#part("I", [Arithmetic], [The numbers, their two operations, the fold of the plane, and what the third ray rules out.])

= The tripod <tripod>

== Numbers, distance, and the plane

#definition(name: [Triaxial numbers])[
  The _signs_ are the elements of $ZZ_3$, written $+ = 0$, $- = 1$, $| = 2$. A _triaxial number_ is $0$ or a pair $(sg, m)$ of a sign and a real _magnitude_ $m > 0$. The set of these numbers is $T$, and $TT = T without {0}$. We write $m_x$ for the magnitude of $x$, with $m_0 = 0$. The distance $d(x, y)$ is $|m_x - m_y|$ if $x$ and $y$ are on one ray, and $m_x + m_y$ otherwise.
] <def-T>
#st(c: "ANum Sign tdist", old: "2.1–2.2")

Identify $(sg, m)$ with the complex number $m ww^sg$. Then $T = {z in CC : z^3 "is real and" >= 0}$. The three unit vectors satisfy $1 + ww + ww^2 = 0$, and this one relation is behind most of what follows. The opposite tripod $-T = {z : z^3 <= 0}$ will matter as well.

#definition(name: [Combination and fusion])[
  For $a, b in T$, the _combination_ $a cm b$ is given by $a cm 0 = 0 cm a = a$, by adding magnitudes if $a$ and $b$ are on one ray, and otherwise by
  $ (sg, m) cm (tau, n) = cases((sg, m - n) & "if" m > n, (tau, n - m) & "if" m < n, 0 & "if" m = n.) $
  The _fusion_ is $(sg, m) fu (tau, n) = (sg + tau, m n)$, with $0 fu a = a fu 0 = 0$.
] <def-ops>
#st(c: "cm fu", old: "3.1, 5.1")

Fusion is multiplication of complex numbers restricted to $T$. So it is commutative and associative with identity $+1$, and $TT$ is a group, isomorphic to $ZZ_3 times RR$ through $(sg, m) |-> (sg, ln m)$. Multiplying by $(sg, c)$ rotates the tripod and scales it, so fusion distributes over combination.

#proposition(name: [Combination as geometry])[
  + $x cm y$ is twice the midpoint of the path from $x$ to $y$.
  + Combining with $z$ moves every point by exactly $m_z$: $d(x, x cm z) = m_z$.
  + Combination does not increase distances: $d(x cm z, y cm z) <= d(x, y)$. It is the only operation with identity $0$ that adds magnitudes along each ray and does not increase distances in either argument.
] <prop-geometry>
#st(c: "half_cm_midpoint tdist_cm_left", old: "3.2, 3.7", note: [parts 1 and 2 in Lean])
#proof[
  Parts 1 and 2 follow by checking the cases. In a tree, the midpoints of $x z$ and $y z$ are at most $d(x, y) slash 2$ apart, which gives the first claim of part 3. For the second, let $ast.op$ be such an operation, and let $a$ and $b$ lie on different rays with magnitudes $A$ and $B$. Then $d(a ast.op b, a) = d(a ast.op b, a ast.op 0) <= B$ and $d(a ast.op b, b) <= A$, while $d(a, b) = A + B$. So $a ast.op b$ is the point of the path from $a$ to $b$ at distance $B$ from $a$, and that point is $a cm b$.
]

== Undoing the operations

Division is easy: $b fu x = a$ has exactly one solution when $b eq.not 0$. Subtraction is not. Write $a se b$ for the set of $x$ with $b cm x = a$, the _separation_ of $a$ and $b$.

#proposition(name: [Separation])[
  The set $a se b$ has one or two elements, and all of them have magnitude $d(a, b)$. It has two exactly when $a = 0 eq.not b$, or when $a$ and $b$ lie on one ray with $0 < m_a < m_b$. In those cases it consists of the two numbers of magnitude $m_b - m_a$ on the rays other than that of $b$. In particular every nonzero number has exactly two opposites.
] <prop-sep>
#st(c: "mem_se se_diff se_same_gt se_same_lt se_ncard_le_two two_opposites size_of_mem_se", old: "3.4, 4.2–4.4")

Powers are complex powers: $(sg, m)^n = (n sg, m^n)$. An $n$-th root of $(tau, a)$ is a number $(sg, a^(1 slash n))$ with $n sg = tau$ in $ZZ_3$. So every number has exactly one $n$-th root if $3$ does not divide $n$. If $3$ divides $n$, the numbers on the ray of $+$ have three roots and those on the other rays have none. The prime $3$ is the only obstruction, and @tower removes it.

= Adding more than two numbers <sums>

== When brackets matter

#theorem(name: [Middle-weight criterion])[
  If $a$, $b$, $c$ lie on at most two rays, then $(a cm b) cm c = a cm (b cm c)$. If they are nonzero and lie on three different rays, with magnitudes $A$, $B$, $C$, then the two sides agree if and only if $B >= A + C$.
] <thm-middle>
#st(c: "cm_assoc_two_rays assoc_three_rays", old: "3.8, 3.9")
#proof[
  Two rays form a real line, on which combination is ordinary addition. Let the rays be different. If $B >= A + C$, both sides are the number of magnitude $B - A - C$ on the ray of $b$, or $0$. Now let $B < A + C$. The rays of $a$ and $c$ together form a real line; give it the coordinate $u$ that is positive on the ray of $c$. If $A >= B$, the left side is at $u = C - A + B$. The right side is at $u = C - A - B$ if $C >= B$, and at $u = B - A - C$ if $C < B$. If $A < B$, the left side is at $u = C - B + A > 0$. The right side is at $u = C - B - A$ if $C >= B$, and at $u = B - A - C < 0$ if $C < B$. In each case the two sides differ.
]

If $A$, $B$, $C$ are independent and uniform on $(0, 1)$, the criterion holds with probability $1 slash 6$, and $(a cm b) cm c$ lies on the ray of $c$ with probability $P(C > |A - B|) = 2 slash 3$: in a chain of additions, the last word usually prevails.

== The fold of the plane

To add several numbers without choosing an order, add the magnitudes on each ray first.

#definition(name: [Flat sum])[
  Let $t_sg$ be the total magnitude of those $x_1, dots, x_n$ that lie on the ray $sg$. The _flat sum_ $flatsum(x_1, dots, x_n)$ lies on the ray with the largest total, and its magnitude is the largest total minus the second largest. It is $0$ if the largest total is attained twice.
] <def-flat>
#st(old: "3.10")

#theorem(name: [The fold])[
  + There is exactly one map $F : CC -> T$ with $F(x + y) = x cm y$ for all $x, y in T$.
  + $F(x_1 + dots.c + x_n) = flatsum(x_1, dots, x_n)$ for all $x_1, dots, x_n in T$. So the flat sum is the only rule for $n$ terms that depends only on their sum in the plane and agrees with combination when all but two terms are $0$.
  + $F(x z) = x fu F(z)$ for $x in T$ and $z in CC$, and $F(z) = 0$ exactly when $z in -T$.
] <thm-fold>
#st(new: true, old: "cf. 5.13", note: [existence and formula in the original; uniqueness new])
#proof[
  Write $z = t_0 + t_1 ww + t_2 ww^2$ with real $t_k$. Since $1 + ww + ww^2 = 0$, the $t_k$ are determined up to adding one constant to all three. Subtracting the smallest leaves at most two nonzero coefficients, both positive, so $z = x + y$ with $x, y in T$. This proves uniqueness. For existence, let $F(z)$ lie on the ray with the largest $t_k$, with magnitude the largest minus the second largest $t_k$. This does not change when a constant is added to all $t_k$, and for $z = x + y$ it is $x cm y$. If $t_k$ are the ray totals of $x_1, dots, x_n$, it is the flat sum. The first claim of part 3 holds because multiplication by $x$ permutes and scales the coefficients. Finally, $F(z) = 0$ if and only if the largest coefficient occurs twice, that is, if $z = -s ww^k$ with $s >= 0$ after subtracting it.
]

#let fold-plane = {
  let R = 78
  let c = 84
  let P(x, y) = ((c + x) * 1pt, (c - y) * 1pt)
  let ang(k) = ANG.at(k)
  let u(a, r) = (r * calc.cos(a), r * calc.sin(a))
  box(width: 2 * c * 1pt, height: 2 * c * 1pt, clip: true, {
    for k in range(3) {
      let a = ang(k)
      let pts = range(13).map(i => { let q = u(a - 60deg + i * 10deg, R); P(..q) })
      place(top + left, polygon(fill: tint.at(k), stroke: none, P(0, 0), ..pts))
      for r in (18, 36, 54) {
        let (x0, y0) = u(a, r)
        for sgn in (-1, 1) {
          // the level set F = (k, r) runs parallel to the two neighbouring half-lines of -T
          let dir = a + sgn * 60deg
          let len = calc.sqrt(R * R - 0.75 * r * r) - r / 2
          let (dx, dy) = u(dir, len)
          place(top + left, line(start: P(x0, y0), end: P(x0 + dx, y0 + dy), stroke: 0.7pt + COL.at(k).lighten(35%)))
        }
      }
    }
    for k in range(3) {
      place(top + left, line(start: P(0, 0), end: P(..u(ang(k) + 180deg, R)), stroke: (paint: luma(60), thickness: 1pt, dash: "dashed")))
      place(top + left, line(start: P(0, 0), end: P(..u(ang(k), R)), stroke: 2pt + COL.at(k)))
    }
  })
}
#figure(
  fold-plane,
  caption: [The fold $F$. Each coloured region is mapped to the ray inside it, and each chevron is collapsed to the point where it crosses that ray. The dashed opposite tripod $-T$ is mapped to $0$. The rays of $+$, $-$ and $|$ are red, blue and green, and the picture is turned by $30 degree$ against the usual position of $CC$.],
) <fig-fold>

The fold explains why associativity fails: $(a cm b) cm c = F(F(a + b) + c)$, and folding too early loses information. The loss can be measured exactly.

#proposition(name: [Bracket gap])[
  Let $a$, $b$, $c$ be nonzero numbers on three different rays, and let $C$ be the smallest of their magnitudes. Every bracketing of $a$, $b$, $c$, in every order, lies at distance exactly $C$ from $flatsum(a, b, c)$.
] <prop-gap>
#st(old: "3.12")
#proof[
  Let the magnitudes be $P >= Q >= C$ on rays $pi$, $kappa$, $gamma$. The flat sum is $(pi, P - Q)$. If the two larger numbers are combined first, the third moves the result by $C$ (@prop-geometry). The other two bracketings stay on the line formed by $pi$ and $kappa$, at the points $P - C - Q$ and $P - (Q - C)$, measured towards $pi$. Both are at distance $C$ from $P - Q$.
]

== A second canonical sum

The fold is not the only reasonable way to add $n$ numbers. Leppy proposed that the largest term should be reduced by the sum of all the others. Completed by the value $0$ when the others outweigh it, this rule also has a geometric meaning.

#proposition(name: [Two sums])[
  Let $S = sum_k t_k$ and let $beta(x_1, dots, x_n)$ be the number of magnitude $max(0, 2 t_sg - S)$ on the ray $sg$ with the largest total.
  + $beta(x_1, dots, x_n)$ is $n$ times the point of $T$ that minimises $sum_i d(x, x_i)^2$.
  + For three rays, let $t_((1)) >= t_((2)) >= t_((3))$ be the ordered totals. For each $lambda in [0, 1]$ the rule "magnitude $max(0, t_((1)) - t_((2)) - lambda t_((3)))$ on the largest ray" is symmetric, continuous, compatible with fusion, and equal to combination for $n = 2$. The flat sum is the case $lambda = 0$, and $beta$ is the case $lambda = 1$.
  + Among these rules, only the flat sum is unchanged when a triple $(+, m), (-, m), (|, m)$ is added.
] <prop-two-sums>
#st(new: true)
#proof[
  For $x = (sg, r)$ the sum of squares is $sum_(x_i in sg) (r - m_i)^2 + sum_(x_i in.not sg) (r + m_i)^2$, with minimum over $r >= 0$ at $r = max(0, 2 t_sg - S) slash n$. If this is positive, $sg$ has more than half of the total, so it is the only such ray, and moving to another ray increases the sum. This proves part 1. In part 2, continuity at a tie $t_((1)) = t_((2))$ holds because the magnitude is $0$ there; the other properties are immediate. For part 3, adding the triple increases all three totals by $m$ and lowers $t_((1)) - t_((2)) - lambda t_((3))$ by $lambda m$.
]

The minimiser in part 1 is the _Fréchet mean_. It is known to be "sticky": it stays at the centre for an open set of data @sticky @basrak. So the two canonical sums reflect two geometries. The flat sum comes from the plane that contains $T$, and $beta$ comes from the intrinsic metric of $T$. The rest of this paper uses the flat sum, because only the fold is compatible with polynomials.

= Two obstructions <obstructions>

Could a cleverer addition be associative? And can combination at least be mapped onto something associative? Both answers are negative, and both proofs use the third ray in an essential way.

== The largest associative quotient

It costs nothing to allow a set $S$ of rays and magnitudes in any linearly ordered abelian group $Gamma$. Write $T_S (Gamma)$ for the resulting numbers.

#theorem(name: [Largest associative quotient])[
  Let $S$ have at least three elements. The map
  $ T_S (Gamma) -> Gamma slash 2 Gamma, quad (sg, m) |-> m + 2 Gamma, quad 0 |-> 0 $
  turns combination into addition. Every map $f$ from $T_S (Gamma)$ to a semigroup with $f(x cm y) = f(x) f(y)$ factors through it.
] <thm-quotient>
#st(new: true, b: "cls_cm semigroup_hom_factors parity_nontrivial", old: "cf. 7.1")
#proof[
  The magnitude of $x cm y$ is $m_x + m_y$ or $plus.minus (m_x - m_y)$, and these agree modulo $2 Gamma$. Now let $f$ be given, and fix a magnitude $m$. For three different rays $a$, $b$, $c$,
  $ f(a, m) = f(a, m) f(0) = f(a, m) f(b, m) f(c, m) = f(0) f(c, m) = f(c, m). $
  So $f(sg, m)$ does not depend on $sg$. Hence $f(sg, m)^2 = f(sg, m) f(tau, m) = f(0)$ for $tau eq.not sg$, and so $f(sg, 2k) = f(0)$ and $f(sg, n + 2 k) = f(sg, n) f(0) = f(sg, n)$ for $n, k > 0$. If $m equiv n$ modulo $2 Gamma$, then $f(sg, m) = f(tau, n)$, and if $m in 2 Gamma$, then $f(sg, m) = f(0)$.
]

#corollary(name: [No exponential function; parity])[
  + If the magnitudes are real, every map from $(T, cm)$ to a semigroup that turns combination into the product is constant. In particular exactly two maps $f : T -> T$ satisfy $f(x cm y) = f(x) fu f(y)$: the constants $+1$ and $0$.
  + If the magnitudes are whole numbers, the largest associative quotient is $ZZ slash 2$. However brackets are placed, the result of combining $x_1, dots, x_n$ has the parity of $m_(x_1) + dots.c + m_(x_n)$.
] <cor-noexp>
#st(new: true, b: "real_semigroup_hom_const parity_nontrivial", c: "no_exponential", old: "7.1")

So with real magnitudes nothing at all survives associatively, and with whole numbers exactly one bit does. The original paper proves part 1 for groups. The version for semigroups also shows that weaker structures, such as $(T, fu)$ with its $0$, do not help.

== No continuous addition with its zero at the branch point

#theorem(name: [No continuous monoid at the branch point])[
  Let $S$ be a finite set with at least three elements. No jointly continuous associative operation on the hedgehog $T_S$ has $0$ as a two-sided identity.
] <thm-nomonoid>
#st(new: true, b: "no_continuous_monoid", old: "cf. 3.6")
#proof[
  Suppose $ast.op$ is such an operation, and let $sg eq.not tau$. The path $(sg, 1 - t) ast.op (tau, t)$, $0 <= t <= 1$, runs from $(sg, 1)$ to $(tau, 1)$, so it passes through $0$. This gives $u, v eq.not 0$ with $u ast.op v = 0$. The map $L : x |-> v ast.op x$ is injective, because $u ast.op L(x) = (u ast.op v) ast.op x = x$. It is continuous, and $L(0) = v eq.not 0$. For small $epsilon$, $L$ maps the arms ${(rho, r) : r <= epsilon}$ into the open ray of $v$, which is an interval. Each arm is mapped injectively and continuously, starting at $v$, so its image is an interval on one side of $v$. There are at least three arms and two sides, so two arms have images on the same side. These images overlap away from $v$, which contradicts injectivity.
]

#corollary(name: [Mirabelle's theorem @mirabelle])[
  No continuous, commutative and associative operation on $T$ adds magnitudes along each ray.
] <cor-mirabelle>
#st(old: "3.6")
#proof[
  From $(sg, r) ast.op (sg, s) = (sg, r + s)$ and continuity as $r -> 0$, we get $0 ast.op (sg, s) = (sg, s)$, and likewise on the right. So $0$ is an identity, and @thm-nomonoid applies.
]

The theorem needs neither commutativity nor a rule on single rays: the position of the identity is enough. Fusion shows that the position matters, since $(T, fu)$ is a continuous monoid whose identity $+1$ lies in the interior of a ray. The obstruction is also local. The space $T$ can be contracted to a point, so no homotopy invariant distinguishes it from the real line; what the proof uses is that three arms do not fit into an interval.

= Rigidity <rigidity>

Combination forgets how to be associative, but it remembers almost everything else. In this section $S$ is any set with at least three elements, and $T_S$ is the hedgehog with rays $S$ and real magnitudes. The first theorem extends Proposition 5.9 of the original paper, which treats maps from one system to itself and grew out of the Onze–Hong method @ellie.

#theorem(name: [Maps preserving combination])[
  Let $f : T_S -> T_(S')$ satisfy $f(x cm y) = f(x) cm f(y)$ for all $x$, $y$. Then either $f = 0$, or there are an injective map $pi : S -> S'$ and a constant $c > 0$ with $f(sg, m) = (pi(sg), c m)$. Conversely, all these maps preserve combination.
] <thm-homs>
#st(b: "hom_classify relabel_hom", old: "5.9", note: [the original proves the case $S = S'$; new here are maps between different systems, and the Lean proof])
#proof[
  Since $f(0) = f(0) cm f(0)$, we have $f(0) = 0$.

  _If $f$ kills one nonzero number, it kills everything._ Let $f(sg, a) = 0$ and $b < a$. For $tau eq.not sg$ we get $f(sg, a - b) = f(sg, a) cm f(tau, b) = f(tau, b)$. So $f(tau, b) = f(tau', b)$ for any two rays $tau, tau' eq.not sg$. These two values combine to $f(0) = 0$, and $x cm x = 0$ only for $x = 0$. So $f(tau, b) = 0$, and then $f(sg, a - b) = 0$ as well. All magnitudes below $a$ are killed, and doubling reaches the rest.

  _Otherwise_ let $b < a$, let $sg, tau, tau'$ be different rays, and put $P = f(sg, a)$, $Q = f(tau, b)$, $Q' = f(tau', b)$, all nonzero. Since $Q cm Q' = 0$, the numbers $Q$ and $Q'$ lie on different rays and have the same magnitude $h$. Moreover $P cm Q = f(sg, a - b) = P cm Q' eq.not 0$. If $P$ were on the ray of $Q$, the two sides would have different magnitudes or different rays; the same holds for $Q'$. If the magnitude $p$ of $P$ were at most $h$, the two sides would lie on different rays or vanish. So $P$ is on neither ray, $p > h$, and $f(sg, a - b)$ lies on the ray of $P$ with magnitude $p - h$. It follows that each ray is mapped into one ray, that different rays go to different rays, and that the magnitude $mu(m)$ of $f(sg, m)$, which is the same for all $sg$, satisfies $mu(a - b) = mu(a) - mu(b)$. A positive additive function on $(0, infinity)$ is increasing, hence linear.
]

On the real line, by contrast, there are additive maps that are not even measurable. The third ray removes them.

== Fusion is the only multiplication

#theorem(name: [All distributive multiplications])[
  Let $mu : T_S times T_S -> T_S$ distribute over combination in both arguments, and suppose it is not identically $0$. Then there are a constant $k > 0$ and a table $L : S times S -> S$, injective in each argument, with
  $ mu((sg, m), (tau, n)) = (L(sg, tau), k m n). $
  For finite $S$, the tables $L$ are the Latin squares on $S$.
] <thm-mult>
#st(new: true, b: "mul_classify")
#proof[
  For fixed $a$ the map $mu(a, dot)$ is $0$ or a relabelling with a scale, by @thm-homs, and the same holds for $mu(dot, b)$. If $mu(a, b) eq.not 0$, then $mu(a, y) eq.not 0$ for all $y eq.not 0$, and then $mu(x, y) eq.not 0$ for all $x, y eq.not 0$. Comparing the two descriptions of $mu((sg, m), (tau, n))$ shows that the sign depends only on $sg$ and $tau$, and that the magnitude is proportional to both $m$ and $n$.
]

#corollary(name: [Uniqueness of fusion])[
  Up to scale, the tripod has $12$ distributive multiplications. Exactly $3$ of them are associative, one for each choice of the ray that carries the identity, and each is isomorphic to fusion.
] <cor-fusion>
#st(new: true, old: "sketch in §5", note: [counts confirmed by enumeration])
#proof[
  There are $12$ Latin squares of order $3$. If $mu$ is associative, so is $L$, and an associative Latin square is a group table. All groups of order $3$ are cyclic, and a group table on three given signs is determined by its identity. A relabelling moves the identity to $+$, and a scaling gives $k = 1$; both preserve combination.
]

Distributivity on both sides is necessary. The operation $(sg, m) ast.op (tau, n) = (tau, m n)$ is associative and distributes over combination in its second argument, but it is not one of the twelve. On four rays there are two associative multiplications up to isomorphism, one for each group of order $4$.

== Symmetries

For an abelian group $A$ let $T_A$ be the hedgehog with rays $A$ and fusion $(sg, m) fu (tau, n) = (sg + tau, m n)$. So $T = T_(ZZ_3)$, and $T_(ZZ_2) = RR$.

#theorem(name: [Maps preserving both operations])[
  Let $A$ have at least three elements. The nonzero maps $T_A -> T_B$ that preserve combination and fusion are the maps $(sg, m) |-> (pi(sg), m)$ for injective homomorphisms $pi : A -> B$. In particular $Aut(T_A) = Aut(A)$.
] <thm-ringhoms>
#st(new: true, c: "mirror_cm Hedgehog.isAut_iff", b: "ring_hom_classify", old: "5.10, 8.2", note: [the community proved the case of automorphisms for $A = ZZ_N$])
#proof[
  By @thm-homs the map is $(sg, m) |-> (pi(sg), c m)$ with $pi$ injective. Applying it to $+1 fu +1 = +1$ gives $c = c^2$, so $c = 1$, and applying it to $(sg, 1) fu (tau, 1)$ gives $pi(sg + tau) = pi(sg) + pi(tau)$.
]

So the tripod has one symmetry besides the identity, the _mirror_, which exchanges $-$ and $|$.

== Several variables

#theorem(name: [One coordinate at a time])[
  Let $f : T_S times T_S -> T_(S')$ preserve combination, taken coordinate by coordinate on the left. Then $f(x, y)$ depends on $x$ only or on $y$ only. By induction, a map $T_S^n -> T_(S')$ that preserves combination is $0$, or it is a relabelling with a scale applied to one coordinate.
] <thm-onecoord>
#st(new: true, b: "hom_prod", note: [the two-variable statement is in Lean])
#proof[
  We have $f(x, y) = g(x) cm h(y)$ with $g(x) = f(x, 0)$ and $h(y) = f(0, y)$. Suppose neither is $0$. By @thm-homs there are $x$, $x'$ on different rays and $y$ with $g(x)$, $g(x')$, $h(y)$ of magnitude $1$ and with $g(x)$ and $g(x')$ on rays different from that of $h(y)$. Then $x cm x' = 0$, so $h(y) = f(x cm x', 0 cm y) = f(x, 0) cm f(x', y) = g(x) cm (g(x') cm h(y)) = g(x)$, a contradiction.
]

This is a failure of the interchange law $(a cm b) cm (c cm d) = (a cm c) cm (b cm d)$: the map $(x, y) |-> x cm y$ itself does not preserve combination. @linear works out what it means for matrices.

// =====================================================================================================
#part("II", [Flat algebra], [Equations built with the flat sum: which signs are needed to solve them, how many zeros they have, and the constants they produce.])

= The tower of signs <tower>

On the tripod, $-1$ has no cube root. Adjoin one: a root $eta$ of $x^3 = -1$ must point a ninth of a turn away from $+$, so nine signs are needed @bravodius. Its cube roots need $27$ signs, and so on. We write a sign as a fraction of a turn. The union of all levels $ZZ_(3^k)$ is the _Prüfer $3$-group_
$ inf3 = ZZ[1 slash 3] slash ZZ, $
the group of fractions of a turn whose denominators are powers of $3$ @prufer @fuchs. Write $T_infinity = T_inf3$.

#proposition(name: [Roots in the tower])[
  Let $n = 3^v w$ with $3 divides.not w$. Every nonzero number of $T_infinity$ has exactly $3^v$ $n$-th roots.
] <prop-tower-roots>
#st(old: "8.1")
#proof[
  Multiplication by $w$ is a bijection of $inf3$. Multiplication by $3^v$ is surjective, and its kernel is the group of signs with denominator dividing $3^v$.
]

#proposition(name: [Symmetries of the tower])[
  + $Aut(T_infinity) = ZZ_3^times$, the group of $3$-adic units. A unit $u$ acts by $(sg, m) |-> (u sg, m)$, and the mirror is $u = -1$.
  + Each prime $p eq.not 3$ gives the symmetry $(sg, m) |-> (p sg, m)$, that is, the $p$-th power with the magnitude restored. The one given by $2$ generates a dense subgroup. For $p = 3$ the map is not a symmetry; it sends each level onto the one below.
  + The symmetries that fix $T$ form the subgroup $1 + 3 ZZ_3 tilde.equiv ZZ_3$. Its closed subgroups other than $1$ are $1 + 3^k ZZ_3$ with $k >= 1$, and $1 + 3^k ZZ_3$ fixes exactly the numbers of level $k$. So the levels of the tower and the closed subgroups correspond as in Galois theory.
] <prop-galois>
#st(c: "Hedgehog.isAut_iff Hedgehog.autEquivUnits", old: "8.2–8.4", note: [in Lean for the finite levels; part 1 follows from @thm-ringhoms; part 3 rephrased])
#proof[
  The endomorphisms of $inf3$ are the $3$-adic integers, which gives part 1 with @thm-ringhoms. In part 2, $2$ generates the units modulo every $3^k$. In part 3, $1 + 3 ZZ_3$ is isomorphic to $ZZ_3$ through the $3$-adic logarithm, and the nontrivial closed subgroups of $ZZ_3$ are the $3^j ZZ_3$. The unit $1 + 3^k$ fixes $sg$ if and only if $3^k sg = 0$.
]

The signs of level $k$ correspond to the $3^k$-th roots of unity in $CC$, and under this correspondence the group of part 1 is the Galois group of $QQ(zeta_(3^infinity))$ over $QQ$, with the prime $p$ acting as its Frobenius element @washington. This is why the primes act on signs.

= Solving flat equations <fta>

A _flat polynomial_ over $T_A$ is an expression $p(x) = flatsum(a_0, a_1 x, dots, a_n x^n)$ with coefficients $a_j = (s_j, alpha_j)$ in $T_A$, where the products are fusions. The degree is $n$ if $a_n eq.not 0$. At $x = (sg, m)$ the term $a_j x^j$ has sign $s_j + j sg$ and magnitude $alpha_j m^j$. Over the tripod, @thm-fold gives
#eqn($p(x) = F(q(x)), quad "where" q(z) = a_0 + a_1 z + dots.c + a_n z^n$) <eq-fold-poly>
is an ordinary polynomial with complex coefficients. A flat polynomial is a complex polynomial, evaluated on the tripod and then folded.

#theorem(name: [Fundamental theorem of flat algebra])[
  Let $A$ be a nontrivial abelian group. The following are equivalent.
  + For every flat polynomial $p$ over $T_A$ of degree at least $1$ and every $c in T_A$, the equation $p(x) = c$ has a solution in $T_A$.
  + $A$ is divisible: for every $n >= 1$ and $sg in A$ there is a $rho in A$ with $n rho = sg$.
] <thm-fta>
#st(new: true, b: "flatClosed_iff flatClosed_of_divisible divisible_of_flatClosed")
#proof[
  Applying the first condition to $x^n = (sg, 1)$ gives divisibility. Conversely, let $A$ be divisible and $c = (kappa, r)$; if $c = 0$, take $r = 0$ and any $kappa$. For a sign $sg$ let $t_tau (m)$ be the total on the ray $tau$ of the terms of $p(sg, m)$, and put
  $ g(m) = t_kappa (m) - max_(tau eq.not kappa) t_tau (m). $
  This function is continuous, and $p(sg, m) = c$ whenever $g(m) = r$. We choose $sg$ so that $g - r$ changes sign. At $m = 0$ only the constant term is present, so $g(0) > r$ if and only if $s_0 = kappa$ and $alpha_0 > r$. In this case choose $sg$ with $s_n + n sg eq.not kappa$, which is possible because $n sg$ takes every value in $A$ and $A$ has at least two elements. For large $m$ the leading term outweighs all others together, so $g(m) -> -infinity$. In all other cases $g(0) <= r$; choose $sg$ with $s_n + n sg = kappa$, so that $g(m) -> infinity$.
]

No finite group with more than one element is divisible. So no finite number of signs is enough, and the reals ($A = ZZ_2$) are not an exception. The whole tower suffices, and nothing smaller does.

#corollary(name: [The flat closure of $T$])[
  Every flat polynomial equation of positive degree over $T_infinity$ has a solution. Conversely, suppose $T subset T_A$ and all flat polynomial equations over $T_A$ are solvable. Then the inclusion of $T$ extends to an embedding $T_infinity -> T_A$. So $T_infinity$ is the smallest extension of $T$ in which flat equations are solvable, it is unique up to isomorphism over $T$, and the group of its symmetries over $T$ is $1 + 3 ZZ_3 tilde.equiv ZZ_3$.
] <cor-closure>
#st(new: true, b: "prufer_flatClosed not_flatClosed_zmod", note: [solvability over $T_infinity$ and failure for every $ZZ_N$ are in Lean; minimality is proved here])
#proof[
  The group $inf3$ is divisible. A divisible group $A$ that contains $ZZ_3$ contains the divisible hull of $ZZ_3$, which is $inf3$, unique up to isomorphism over $ZZ_3$ @fuchs. Now apply @thm-ringhoms and @prop-galois.
]

The first open problem of the original paper asks whether every flat polynomial equation is solvable once enough signs are adjoined, and which groups of signs are enough. The answer is yes, and the groups are the divisible ones. So $T_infinity$ plays the part for $T$ that $CC$ plays for $RR$, with a difference: $CC$ is reached from $RR$ in one step of degree $2$, while $T_infinity$ is infinitely many steps above $T$. The difference is in how values are distributed.

#proposition(name: [How often values are taken])[
  Let $p$ be a flat polynomial of degree $n >= 1$ over $T_infinity$ with $p(0) eq.not 0$. Every $c$ on the half-open segment from $0$ to $p(0)$, including $0$ and excluding $p(0)$, is taken infinitely often. Every other $c in T_infinity$ is taken at least once and only finitely often.
] <prop-values>
#st(new: true)
#proof[
  Write $p(0) = (s_0, alpha_0)$. Let $c = 0$, or $c = (s_0, r)$ with $r < alpha_0$. For all but finitely many signs $sg$ the leading term is not on the ray $s_0$. For each such $sg$ the lead of the ray $s_0$ over the others starts at $alpha_0$ and tends to $-infinity$, so it takes the value $r$ (or $0$).

  For any other $c = (kappa, r)$ with $r > 0$, let $p(sg, m) = c$. If the terms of positive degree all avoid the ray $kappa$, its total is the constant $alpha_0$ if $kappa = s_0$ and $0$ otherwise. So $kappa = s_0$ and $r <= alpha_0$, hence $r = alpha_0$. Then the other totals vanish, and $m = 0$. In the remaining case $s_j + j sg = kappa$ for some $j$ with $1 <= j <= n$, which allows only finitely many $sg$. On one ray, infinitely many solutions would give an identity $t_kappa - t_tau = r$ between polynomials with no power in common. That forces $t_tau = 0$ and $t_kappa = r$, with $t_tau$ the largest of the other totals. Then no term of positive degree is left, a contradiction. Existence is @thm-fta.
]

= Zeros of flat polynomials <zeros>

With finitely many rays the number of zeros is finite, and the question is how large it can be. Let $Z_N (n)$ be the largest number of nonzero zeros of a flat polynomial of degree $n$ over $T_(ZZ_N)$. Two rays give the real line, and $Z_2 (n) = n$. The original paper conjectured $Z_N (n) = (N - 1) n$, on the evidence of a computer search. That many zeros can always be reached. Give all coefficients the sign $+$ and choose their magnitudes so that, as $m$ grows, each term in turn outweighs all the others together. On a ray $sigma eq.not 0$ neighbouring terms have different signs, so the largest total changes ray $n$ times, and there are $N - 1$ such rays. The upper bound, however, fails.

== The mechanism

Over the tripod, @eq-fold-poly and @thm-fold show that $x$ is a zero of $p$ if and only if $q(x) in -T$. So flat zeros are the points where the curve $m |-> q(m ww^sg)$ meets the three half-lines of $-T$, a tropical line @tropical. In terms of totals, a zero is a point where the largest of the ray totals is attained twice. Consider
$ p(x) = flatsum(10, 19 x, 19 x^2, 10 x^3). $
On the ray of $-$ the four terms have signs $0, 1, 2, 0$. The first and last add up on one ray to $10 + 10 m^3$, while $19 m$ and $19 m^2$ stand alone. Four terms give three changes of ray, but the largest total passes through the rays $0, 1, 0, 2, 0$, which gives four zeros (@fig-humps). The ray of $|$ is the mirror image. On the ray of $+$ all terms agree, and there are no zeros. The total is $8$, and the conjecture allows $6$.

#let humps = {
  let W = 330
  let Hh = 128
  let (x0, x1) = (-1.25, 1.25)
  let (y0, y1) = (0.90, 1.012)
  let X(u) = (u - x0) / (x1 - x0) * W
  let Y(v) = Hh - (v - y0) / (y1 - y0) * Hh
  let f(m, j) = 19 * calc.pow(m, j) / (10 + 10 * calc.pow(m, 3))
  let root(j, lo, hi) = {
    let (a, b) = (lo, hi)
    let up = f(a, j) < 1
    for _ in range(40) { let c = (a + b) / 2; if (f(c, j) < 1) == up { a = c } else { b = c } }
    a
  }
  let cur(j) = range(0, 201).map(i => { let u = x0 + (x1 - x0) * i / 200; (X(u), Y(f(calc.exp(u), j))) }).filter(p => p.at(1) <= Hh)
  let zs = (root(1, 0.6, 0.79), root(1, 0.79, 1.0), root(2, 1.0, 1.26), root(2, 1.26, 1.7))
  box(width: (W + 60) * 1pt, height: (Hh + 34) * 1pt, {
    let o = 40pt
    place(top + left, dx: o, rect(width: W * 1pt, height: Hh * 1pt, stroke: 0.5pt + luma(170)))
    place(top + left, dx: o, line(start: (0pt, Y(1) * 1pt), end: (W * 1pt, Y(1) * 1pt), stroke: 1.4pt + COL.at(0)))
    for j in (1, 2) {
      let ps = cur(j)
      for (a, b) in ps.zip(ps.slice(1)) {
        place(top + left, dx: o, line(start: (a.at(0) * 1pt, a.at(1) * 1pt), end: (b.at(0) * 1pt, b.at(1) * 1pt), stroke: 1.4pt + COL.at(j)))
      }
    }
    for z in zs {
      place(top + left, dx: o + X(calc.ln(z)) * 1pt - 3pt, dy: Y(1) * 1pt - 3pt, circle(radius: 3pt, fill: black, stroke: 0.6pt + white))
    }
    let lab(u, v, col, t) = place(top + left, dx: o + X(u) * 1pt, dy: Y(v) * 1pt, text(size: 8.5pt, fill: col, t))
    lab(-1.2, 1.0085, COL.at(0), $10 + 10 m^3$)
    lab(-0.80, 0.962, COL.at(1), $19 m$)
    lab(0.60, 0.962, COL.at(2), $19 m^2$)
    for v in (0.92, 0.96, 1.0) { place(top + left, dx: 8pt, dy: Y(v) * 1pt - 4pt, text(size: 8pt, str(v))) }
    for m in (0.4, 0.6, 1, 1.6, 2.5) { place(top + left, dx: o + X(calc.ln(m)) * 1pt - 6pt, dy: Hh * 1pt + 5pt, text(size: 8pt, str(m))) }
    place(top + left, dx: o + W / 2 * 1pt - 10pt, dy: Hh * 1pt + 19pt, text(size: 9pt, $m$))
  })
}
#figure(
  humps,
  caption: [The three ray totals of $flatsum(10, 19 x, 19 x^2, 10 x^3)$ at $x = (-, m)$, each divided by $10 + 10 m^3$ (logarithmic scale in $m$). The largest total changes four times, at the black points, although the sequence of four terms changes ray only three times.],
) <fig-humps>

#theorem(name: [A cubic with eight zeros])[
  The flat polynomial $flatsum(10, 19 x, 19 x^2, 10 x^3)$ over the tripod has exactly $8$ nonzero zeros.
] <thm-eight>
#st(new: true, b: "eight_zeros not_zeroConjecture")
#proof[
  On the ray of $-$ or $|$, compare the totals $10 + 10 m^3$, $19 m$ and $19 m^2$ at $m = 0, 4 slash 5, 1, 5 slash 4, 2$. The largest is the first, second, first, third and first respectively, so there are at least four zeros on each of these rays. Conversely, a tie between $19 m$ and $19 m^2$ occurs only at $m = 1$, below $20$. So every zero solves $10 m^3 - 19 m + 10 = 0$ or $10 m^3 - 19 m^2 + 10 = 0$, and each of these has two positive roots by Descartes' rule @descartes.
]

== The conjecture fails for every number of rays

#theorem(name: [More than $(N - 1) n$ zeros])[
  Let $N >= 3$. Put $n_0 = 3$ if $N$ is even, and let $n_0$ be the smallest prime factor of $N$ if $N$ is odd. Then $Z_N (n) > (N - 1) n$ for every $n >= n_0$. On the other hand, $Z_N (n) <= (N - 1)^2 n$ for all $n$.
] <thm-allN>
#st(new: true, note: [checked by exact arithmetic for 14 values of $N$, `notes/flat/zero_counterexamples.py`])
#proof[
  We say that a zero is a _crossing_ if the ray with the strictly largest total is different on its two sides. Crossings persist when the coefficients change slightly.

  _Odd $N$, degree $p = n_0$._ For $0 < j < p$ let $beta_j$ be the minimum over $m > 0$ of $(1 + m^p) slash m^j$. It is attained at a single point $m_j$, and these points are different. Put $beta_0 = beta_p = 1$. As a function of $j$, $log beta_j = inf_u (log(1 + e^(p u)) - j u)$ is strictly concave. Let $p(x) = flatsum(1, b_1 x, dots, b_(p-1) x^(p-1), x^p)$ with $b_j$ slightly larger than $beta_j$. On the ray $sg$ the term of degree $j$ has sign $j sg$. The order of $sg eq.not 0$ is a divisor of $N$, so it is at least $p$.
  - If the order is $p$, the first and last terms share the ray $0$ and the others are alone. Near each $m_j$ the term $b_j m^j$ rises just above $1 + m^p$, while all other single terms stay below it. This gives two crossings for each $j$, so $2 (p - 1)$ crossings. There are $p - 1$ such rays.
  - If the order is larger, all $p + 1$ terms are alone. By strict concavity each is the largest somewhere, which gives $p$ crossings. There are $N - p$ such rays.
  The total is $(N - p) p + 2 (p - 1)^2 = (N - 1) p + (p - 1)(p - 2) > (N - 1) p$.

  _Even $N >= 4$, degree $3$._ Take the magnitudes $10, 19, 19, 10$ with signs $0, 1, -1, 0$. On the ray $sg$ the signs of the terms are $0$, $1 + sg$, $2 sg - 1$, $3 sg$. The first and third are different, and so are the second and fourth, because $N$ is even. If all four are different, there are $3$ crossings, because $10$, $19 m$, $19 m^2$, $10 m^3$ are largest in turn. If neighbouring signs coincide, each coincidence costs one crossing: for $sg = -1$ the signs are $0, 0, -3, -3$ with one crossing, and for $sg = 2$ they are $0, 3, 3, 6$ with two crossings. This matches the count of changes of ray, whose sum over all $sg$ is $3 (N - 1)$. The exception is $3 sg = 0$ with $sg eq.not 2$, for instance $sg = 0$. Then the first and last terms share a ray, the other two are alone, and there are $4$ crossings instead of $3$. So the total is at least $3 (N - 1) + 1$.

  _Larger degrees._ Let $p$ have degree $n$ and $z$ crossings. Add a term $epsilon x^(n+1)$ with a very small $epsilon > 0$. The $z$ crossings persist. For large $m$ the largest total passes from the ray of the old leading term to that of the new one, and on $N - 1$ of the $N$ rays these are different. So there are at least $z + N - 1$ crossings.

  _Upper bound._ On the ray $sg$ list the signs of the nonzero terms in order of degree, and let $c_sg$ be the number of changes, as the original paper does. If neighbouring terms have degrees differing by $g$, the sign changes on at most $N - 1$ rays if $g = 1$, and on at most $N <= (N - 1) g$ rays otherwise. So $sum_sg c_sg <= (N - 1) n$. Each zero on the ray $sg$ is a root of a difference $t_alpha - t_beta$ of two totals. By Descartes' rule the number of roots of this difference is at most the number of changes in the list restricted to $alpha$ and $beta$. Such a change joins an entry to the next occurrence of the other sign, with neither sign in between. Attach it to the last entry of the block, in the full list, that contains its first entry: each of the $c_sg$ blocks other than the last gets at most $N - 1$ changes. So there are at most $(N - 1) c_sg$ zeros on the ray $sg$.
]

#remark[
  The original paper reports a random search that found exactly $2n$ zeros on the tripod for $n <= 7$, "and none with more". The polynomials with more zeros occupy a thin region: for $flatsum(1, b x, b x^2, x^3)$ the count $8$ needs $1.8899 < b < 2$. A search that starts from generic coefficients misses it easily.
]

== The tripod

For three rays the count can be made nearly exact. The proof keeps track of what Descartes' rule wastes.

#theorem(name: [Zeros on the tripod])[
  $Z_3 (1) = 2$, $Z_3 (2) = 4$, $Z_3 (3) = 8$, and $Z_3 (n) <= 4n - 6$ for $n >= 4$, with equality for $n = 4, 5, 6$.
] <thm-tripod-zeros>
#st(new: true, old: "cf. 12.2, 12.3", note: [upper bound by proof; attained by exact certificates])
#proof[
  Fix a ray, let $w$ be the list of signs of the nonzero terms in order of degree, and merge equal neighbours into blocks. Let $c$ be the number of changes and $r$ the number of inner blocks whose two neighbours differ from each other, so $r <= c - 1$. We claim that the number of zeros on the ray is at most $f(c)$, where
  $ f(0) = 0, quad f(1) = 1, quad f(c) = 2c - 2 "for" c = 2, 3, quad f(c) = 2c - 3 "for" c >= 4. $

  _Counting roots._ For each pair of signs, Descartes' rule bounds the positive roots of the difference of totals, with multiplicity, by the number of changes in $w$ restricted to that pair. A change in a restricted list joins two neighbouring blocks, or the two neighbours of a block of the third sign. So the bounds for the three pairs add up to $c + r$. Now let $u$ be the list of signs of the strictly largest totals, from small to large $m$, with $X$ crossings and $Y$ zeros at which the largest ray stays the same. A crossing uses at least one root, and a zero of the second kind uses a double root. In addition, let $alpha, beta, gamma$ be three different consecutive entries of $u$. Then $t_alpha - t_gamma$ changes sign between the crossing from $alpha$ to $beta$ and the one from $beta$ to $gamma$, and this root has not been counted. Different triples give different roots. If $r(u)$ is the number of such triples,
  #eqn($X + 2 Y + r(u) <= c + r.$) <eq-budget>
  For $c <= 1$ this gives $f(c)$. Let $c >= 2$, and let $z = X + Y$. By @eq-budget, $z <= 2c - 1$.

  _The value $z = 2c - 1$ is impossible._ It would need $Y = r(u) = 0$, so $u$ alternates between two signs. All zeros are then roots of one difference, and $z <= c < 2c - 1$.

  _The value $z = 2c - 2$ is impossible for $c >= 4$._ By @eq-budget, $(c - 1 - r) + Y + r(u) <= 1$. If $r(u) = 0$, then as before $X <= c$ and $z <= c + 1 < 2c - 2$. Otherwise $r(u) = 1$, $Y = 0$ and $r = c - 1$, so $w$ runs cyclically through the three signs. Exactly one triple of $u$ consists of three different signs $alpha, beta, gamma$, so $u$ alternates between $alpha$ and $beta$ before it, and between $beta$ and $gamma$ after it. No crossing uses the pair ${alpha, gamma}$. So $z <= (2c - 1) - V$, where $V$ is the number of changes in $w$ restricted to $alpha$ and $gamma$. Since $w$ has at least five blocks and is cyclic, $V >= 2$, and $z <= 2c - 3$.

  _Summing over the rays._ As in the proof of @thm-allN, $c_+ + c_- + c_| <= 2n$, and each $c_sg$ is at most $n$. For $n <= 3$ the maximum of $f(c_+) + f(c_-) + f(c_|)$ under these conditions is $2, 4, 8$. Let $n >= 4$. If some $c_sg$ is $0$, the sum is at most $2 f(n) = 4n - 6$. If all are at least $2$, it is at most $sum (2 c_sg - 2) <= 4n - 6$. If one of them is $1$ and the other two are at least $2$, these two add up to at most $2n - 1$. If they add up to $2n - 1$, they are $n$ and $n - 1$, and the sum is at most $1 + (2n - 3) + (2n - 4) = 4n - 6$; if they add up to less, it is at most $1 + (4n - 4) - 4 = 4n - 7$. If two are $1$, it is at most $2 + 2n - 3 <= 4n - 6$.

  _The bounds are attained_ by the polynomials in @tab-zeros and, for $n = 1$, by $flatsum(1, x)$.
]

#figure(
  {
    set text(size: 0.88em)
    table(
      columns: (auto, 44%, auto, auto, auto), align: (center, left, center, center, center), inset: 5pt, stroke: 0.5pt + luma(180),
      table.header([*degree*], [*coefficients, all on the ray of $+$*], [*zeros*], [*conjectured maximum*], [*bound of @thm-tripod-zeros*]),
      [$2$], [$2, 5, 2$], [$4$], [$4$], [$4$],
      [$3$], [$10, 19, 19, 10$], [$8$], [$6$], [$8$],
      [$4$], [$22, 58, 100, 80, 44$], [$10$], [$8$], [$10$],
      [$5$], [$56, 163, 297, 300, 182, 59$], [$14$], [$10$], [$14$],
      [$6$], [$2140, 5466, 9789, 10000, 7731, 3411, 1056$], [$18$], [$12$], [$18$],
      [$7$], [$43, 262, 961, 2089, 3000, 2868, 1620, 566$], [$20$], [$14$], [$22$],
    )
  },
  kind: table,
  caption: [Flat polynomials on the tripod with many zeros. The counts are certified with exact rational arithmetic in `notes/flat/zero_counterexamples.py`.],
) <tab-zeros>

The coefficients in the table were found by linear programming, once the order in which the rays must take the lead was known. A computer enumeration of the possible orders for polynomials without missing terms suggests the exact answer.

#conjecture(name: [Zeros on the tripod])[
  For $n >= 4$, $Z_3 (n) = 4n - 6$, except that $Z_3 (n) = 4n - 8$ if $n >= 7$ and $n equiv 1$ modulo $3$.
] <conj-tripod>
#st(new: true, note: [proved for $n = 4, 5, 6$; for $n = 7$ the value $20$ is attained])

Copies of the sextic in @tab-zeros can be glued. Multiplying a polynomial by $x^6$ does not change its signs on any ray, since $6 sigma = 0$. So take the terms of $x^(6 i) p(delta_i x)$ for $i = 0, dots, k - 1$, with $delta_(i + 1)$ much smaller than $delta_i$, scaled so that the last term of each copy is the first term of the next. Near $m = 1 slash delta_i$ only copy number $i$ matters, and its $18$ crossings persist. This gives $Z_3 (6 k) >= 18 k$, so $3 <= limsup Z_3 (n) slash n <= 4$. For general $N$, @thm-allN leaves a factor of about $N - 1$ between the bounds. The upper envelopes of functions whose graphs meet a bounded number of times have been studied since Davenport and Schinzel @davenportschinzel. Here the total number of meetings is bounded instead, which seems to be a different problem.

= Golden, plastic and their relatives <constants>

The original paper finds the golden ratio, the plastic number and the $k$-nacci constants on the tripod, in separate sections. They all come from one theorem. In this section the signs are $ZZ_N$.

#theorem(name: [One theorem for $x^k = x cm c$])[
  Let $k >= 2$ and $c = (sg_c, a)$ with $a > 0$. The solutions of $x^k = x cm c$ over $T_(ZZ_N)$ are
  + _outward:_ $(sg_c, r)$ with $r^k = r + a$, if $(k - 1) sg_c = 0$;
  + _through $0$:_ $(s, m)$ with $m^k + m = a$, for each $s eq.not sg_c$ with $k s = sg_c$;
  + _inward:_ $(s, m)$ with $m^k = m - a$, for each $s eq.not sg_c$ with $(k - 1) s = 0$.
  The first two equations have exactly one positive root each. The third has two, one or none, according to whether $a$ is less than, equal to or greater than $a_* = (1 - 1 slash k) k^(-1 slash (k - 1))$.
] <thm-constant>
#st(old: "9.5–9.7")
#proof[
  Let $x = (s, m)$; $x = 0$ is not a solution. If $s = sg_c$, then $x cm c = (sg_c, m + a)$, and comparing with $x^k = (k s, m^k)$ gives the first case. If $s eq.not sg_c$ and $m < a$, then $x cm c = (sg_c, a - m)$, which gives the second. If $m > a$, then $x cm c = (s, m - a)$, which gives the third. For $m = a$ the right side is $0$. The function $r^k - r$ is at most $0$ on $(0, 1]$ and increases to infinity after that, and $m^k + m$ increases. The maximum of $m - m^k$ is $a_*$.
]

#corollary(name: [Counting])[
  Let $g = gcd(k, N)$ and $h = gcd(k - 1, N)$, and let $e in {0, 1, 2}$ be the number of positive roots of $m^k = m - a$. If $(k - 1) sg_c = 0$, there are exactly $1 + (g - 1) + e (h - 1)$ solutions. Otherwise there are exactly $t + e h$, with $t = g$ if $g$ divides $sg_c$ and $t = 0$ if not.
] <cor-count>
#st(old: "9.9")
#proof[
  The equation $k s = sg_c$ has $g$ solutions or none, and $(k - 1) s = 0$ has $h$. If $(k - 1) sg_c = 0$, then $sg_c$ is a solution of both, and it has to be left out.
]

#corollary(name: [Golden and plastic numbers])[
  + On the tripod, $x^2 = x cm +1$ has exactly one solution, the golden ratio $phi$ on the ray of $+$.
  + On the tripod, $x^3 = x cm +1$ has exactly one solution on each ray: the plastic number $rho approx #num(RHO)$ on the ray of $+$, and $-kappa$ and $|kappa$ with $kappa^3 + kappa = 1$, $kappa approx #num(KAP)$.
  + On $N$ rays, $x^N = x cm +1$ has exactly one solution on each ray.
] <cor-golden>
#st(c: "gold_unique plastic_exists_unique kappa_exists_unique cube_golden_iff", old: "9.1, 9.3, 9.4", note: [parts 1 and 2 in Lean])
#proof[
  Here $sg_c = 0$ and $a = 1 > a_*$, so there are no inward solutions. Take $(k, N) = (2, 3)$, $(3, 3)$ and $(N, N)$ in @thm-constant.
]

If $c$ is a unit $(sg_c, 1)$, the solutions through $0$ and outward sit exactly on the $k$-th roots of $c$. So the plastic equation finds the cube roots: over nine signs, $x^3 = x cm -1$ has the solutions $kappa eta$, $kappa (-eta)$ and $kappa (|eta)$, where $eta$ is a cube root of $-1$. This was Otoor's question about how the plastic number and $eta$ are related.

#proposition(name: [$k$-nacci numbers])[
  Let $k >= 2$. The equation $x^k = flatsum(1, x, dots, x^(k - 1))$ over $T_(ZZ_N)$ has exactly one solution on the ray of $+$, the $k$-nacci constant. On the ray of a sign $sg eq.not 0$ of order $M$ it has a solution if and only if $M$ divides $k$. The solution is then unique, and its magnitude is the root in $(0, 1)$ of $m^k (2 + m + m^2 + dots.c + m^(M - 1)) = 1$.
] <prop-nacci>
#st(old: "9.10")
#proof[
  On the ray of $+$ the equation is the real one. Let $sg$ have order $M >= 2$. The total on the ray $i sg$ is $t_i = sum_(j equiv i) m^j$, over $j < k$ with $j equiv i$ modulo $M$. If $m < 1$, the largest total is $t_0$, and the left side lies on the ray $k sg$, so $M$ must divide $k$. The second largest is then $t_1 = m t_0$, and $t_0 = (1 - m^k) slash (1 - m^M)$. The equation $t_0 - t_1 = m^k$ becomes $1 - m^k = m^k (1 + m + dots.c + m^(M - 1))$, which is the stated one; its left side increases with $m$ and passes through $1$ once in $(0, 1)$. If $m = 1$, then either $M$ divides $k$ and the flat sum is $0$, or the largest total is again $t_0$, possibly tied, and $k sg eq.not 0$. If $m > 1$, the largest total is on the ray $(k - 1) sg eq.not k sg$.
]

#remark(name: [Fibonacci by combination])[
  The recursion $x_(n+1) = x_n cm x_(n - 1)$ depends on its seeds in the same way as on the real line, since two seeds span at most two rays. From $+1$ and $-1 slash phi$ it alternates between the two rays with magnitudes $phi^(-n)$ (†`cfib_balanced`), and from generic seeds it settles on one ray and grows like $phi^n$.
]

= The flat exponential <flatexp>

No exponential function exists in the sense of @cor-noexp, but the exponential series can be summed flatly. The fold does the work.

#theorem(name: [Flat power series])[
  Let $h(z) = sum c_j z^j$ be a power series with coefficients in $T subset CC$ that converges for all $z$. For $x in T$, the flat sum of the terms $c_j x^j$, taken from their total magnitudes on the three rays, is $F(h(x))$. In particular the flat exponential is $E(x) = F(e^x)$.
] <thm-series>
#st(new: true, old: "cf. 10.1, 10.2", note: [for the exponential series this is in the community's book @book])
#proof[
  The totals $t_k$ converge, and $h(x) = t_0 + t_1 ww + t_2 ww^2$. Now apply the formula for $F$ in @thm-fold.
]

#corollary(name: [The damped wave])[
  $E(+r) = +e^r$. On the ray of $|$, $E(|r) = F(e^(-r slash 2) e^(-i theta))$ with $theta = sqrt(3) r slash 2$, which is a spiral folded onto the tripod. It vanishes exactly at $r = 2 pi (2 j + 1) slash (3 sqrt(3))$, $j = 0, 1, 2, dots$. Between consecutive zeros it stays on one ray, in the cyclic order $+, |, -, +, dots$, and its magnitude is at most $e^(-r slash 2)$.
] <cor-wave>
#st(old: "10.2")
#proof[
  We have $|r = r ww^2$ and $ww^2 = -1 slash 2 - i sqrt(3) slash 2$. By @thm-fold, $F$ vanishes exactly on $-T$, that is, where $theta$ is an odd multiple of $pi slash 3$. Between these angles $F$ stays on one ray. On the unit circle, $F$ has magnitude at most $1$, since the largest and second largest of $2 / 3 cos(psi)$, $2 / 3 cos(psi plus.minus 2 pi slash 3)$ differ most at $psi = 0$, by $2 slash 3 + 1 slash 3$.
]

The same holds for every entire function with Taylor coefficients in $T$. The series of the sine is not of this kind: its coefficient $-1 slash 3!$ is a negative real number, which lies on $-T$ and not on $T$.

// =====================================================================================================
#part("III", [Abstract structure], [The category of these systems, the linear algebra over them, and what homotopy theory sees.])

= The category of hedgehogs <category>

Rigidity makes the category of all these systems small enough to describe completely. Let $cal(H)$ be the category whose objects are the hedgehogs $T_S$ for finite sets $S$ with at least three elements, and whose morphisms are the nonzero maps that preserve combination. Let $"FI"_(>=3)$ be the category of finite sets with at least three elements and injections.

#theorem(name: [The category of hedgehogs])[
  + $cal(H)$ is equivalent to $"FI"_(>=3) times RR_(>0)$, where the group $RR_(>0)$ is regarded as a category with one object.
  + The classifying space of $cal(H)$ is an Eilenberg–MacLane space $K(RR, 1)$, with $RR$ taken as a discrete group. So $pi_1 (|cal(H)|) tilde.equiv RR$ and all higher homotopy groups vanish.
  + The category of the systems $T_A$ with both operations, for abelian groups $A$ with at least three elements, and nonzero maps, is equivalent to the category of these groups and injective homomorphisms.
] <thm-category>
#st(new: true, note: [from @thm-homs and @thm-ringhoms])
#proof[
  Parts 1 and 3 restate @thm-homs and @thm-ringhoms; nonzero maps are injective, so they are closed under composition. For part 2, fix a set $X$ with three elements. The inclusions $S -> S union.sq X <- X$ are natural in $S$. They connect the identity functor of $"FI"_(>=3)$ with a constant functor through the functor $S |-> S union.sq X$. Natural transformations induce homotopies, so $|"FI"_(>=3)|$ is contractible, and what remains is $B RR_(>0)$, with $RR_(>0) tilde.equiv RR$ through the logarithm.
]

So the loops in the space of all such number systems record exactly one thing, the change of the unit of magnitude. The signs contribute nothing to its homotopy, because any two sets of signs can be embedded in a third.

The category $"FI"$ is well known from representation stability @fimodules: a functor from $"FI"$ to vector spaces packages a compatible sequence of representations of the symmetric groups. Any linear invariant of hedgehogs that is natural for maps preserving combination, and does not depend on scale, is such a functor on sets of size at least three.

= Linear algebra and K-theory <linear>

== Matrices

Let $M$ be a map $T^n -> T^m$ that is _linear_: it preserves combination coordinate by coordinate, and it commutes with fusion by elements of $T$.

#theorem(name: [Linear algebra over $T$])[
  + The linear maps $T^n -> T^m$ are given by the $m times n$ matrices over $T$ with at most one nonzero entry in each row.
  + The invertible linear maps $T^n -> T^n$ form the group $G L_n (T) = TT wreath Sigma_n$ of matrices with exactly one nonzero entry in each row and each column.
  + Its elements with entries of magnitude $1$ form the complex reflection group $G(3, 1, n)$ of order $3^n n!$.
] <thm-linear>
#st(new: true, note: [from @thm-onecoord])
#proof[
  By @thm-onecoord each coordinate of $M$ is $0$ or depends on one variable $x_j$ through a map $phi$ that preserves combination. As $phi$ commutes with fusion, $phi(x) = x fu phi(+1)$. Conversely, such matrices define linear maps by distributivity. A matrix with at most one nonzero entry per row is invertible in this class exactly if it is a permutation matrix with nonzero entries of $T$ in place of the $1$s.
]

These matrices multiply without ever using combination, since no entry of a product has two nonzero terms. So matrix multiplication over $T$ is associative although addition is not. On the real line the situation is entirely different: every linear form is additive, and one obtains $G L_n (RR)$.

In the literature, a group $mu_k$ of roots of unity with a zero added is known as $FF_(1^k)$, an extension of the hypothetical field with one element, and $mu_k wreath Sigma_n$ is its general linear group @f1land @chulorscheid. There the absence of addition is a convention. Here there is an addition, and it is @thm-onecoord that forces the matrices into this shape.

== K-theory

The K-theory of a ring is built from its groups $G L_n$. The groups $G L_n (T)$ allow the same construction. Let $KK(T)$ be the spectrum obtained by group completion from the symmetric monoidal category of the modules $T^n$ and their isomorphisms, where $TT tilde.equiv ZZ_3 times RR$ has its usual topology. In the same way, $KK(T_A)$ is defined for every abelian group $A$ of signs, taken as discrete.

#theorem(name: [K-theory of $T$ and of the tower])[
  + $KK(T_A) tilde.eq Sigma^infinity_+ B A$ for every $A$ with at least three elements. In particular $KK(T) tilde.eq Sigma^infinity_+ B ZZ_3$, and
    $ K_0 (T) = ZZ, quad K_1 (T) = ZZ slash 2 plus.o ZZ slash 3, quad K_2 (T) = ZZ slash 2, quad K_3 (T) = ZZ slash 24 plus.o ZZ slash 3. $
  + After completion at $3$, $KK(T_infinity)$ is equivalent to $Sigma^infinity_+ CC P^infinity$. Inverting the Bott class and completing at $3$ again gives $K U_3$, the $3$-completion of complex K-theory.
  + Under this equivalence a symmetry $u in ZZ_3^times = Aut(T_infinity)$ acts on $K U_3$ as the Adams operation $psi^u$. The mirror acts as complex conjugation, and the prime $p eq.not 3$ acts as $psi^p$. The spectrum of continuous homotopy fixed points of all symmetries is the $K(1)$-local sphere at the prime $3$.
  + Let $U_0 = ZZ_3^times$, and $U_j = 1 + 3^j ZZ_3$ for $j >= 1$. After $K(1)$-localisation at $3$, the K-theory of the system with $3^k$ signs is a product of ring spectra,
    $ L_(K(1)) KK(T_(ZZ_(3^k))) tilde.eq product_(j = 0)^k K U_3^(h U_j), $
    with one factor for each class of signs under the symmetries: the signs of order $3^j$ form one class, and $U_j$ is the stabiliser of each of them.
] <thm-ktheory>
#st(new: true, note: [deduced from cited theorems and @thm-linear])
#proof[
  + The category of modules $T_A^n$ is the free symmetric monoidal groupoid on the group $T_A^times = A times RR$, by the analogue of @thm-linear. By the theorem of Barratt, Priddy, Quillen and Segal @barrattpriddy its group completion is $Sigma^infinity_+ B(A times RR)$, and $RR$ is contractible. For $A = ZZ_3$ the homotopy groups are $pi_n^s plus.o pi_n^s (B ZZ_3)$. The reduced integral homology of $B ZZ_3$ is $ZZ slash 3$ in odd degrees and $0$ in even degrees, and the stable stems have no $3$-torsion in degrees $1$ and $2$. So $pi_n^s (B ZZ_3)$ is $ZZ slash 3$, $0$, $ZZ slash 3$ for $n = 1, 2, 3$.
  + The inclusion of $inf3$ into the circle group gives a map $B inf3 -> B S^1 = CC P^infinity$. Its homotopy fibre is $K(ZZ[1 slash 3], 1)$, which has no homology modulo $3$. So the map is an equivalence on homology modulo $3$, and it induces an equivalence of suspension spectra after completion at $3$. By Snaith's theorem @snaith, inverting the Bott class $beta in pi_2 (Sigma^infinity_+ CC P^infinity)$ gives $K U$.
  + The unit $u$ acts on $pi_2$ of the completed $CC P^infinity$ by multiplication by $u$. So it sends the class of the universal line bundle to its $u$-th power, and this property characterises $psi^u$. The statement about fixed points is the case of height $1$ and the prime $3$ of a theorem of Devinatz and Hopkins @devinatzhopkins; the relevant Morava stabiliser group is $ZZ_3^times$.
  + Carmeli, Schlank and Yanovski @cyclotomic split off from the group ring of $B ZZ_(3^j)$ the group ring of $B ZZ_(3^(j-1))$, and call the other factor a cyclotomic extension of height $1$ (Proposition 4.5 in the numbering of arXiv:2103.02471). By their Theorem 5.8 it is the Galois extension of the $K(1)$-local sphere classified by the determinant of the Morava stabiliser group modulo $3^j$. They do not spell out the case of height $1$. There the stabiliser group is $ZZ_3^times$ and its determinant is the identity, so the classifying map is the reduction $ZZ_3^times -> (ZZ slash 3^j)^times$ with kernel $U_j$, and the extension is $K U_3^(h U_j)$. The signs of order $3^j$ are permuted transitively by $ZZ_3^times$, with stabiliser $U_j$. The ranks agree: the factors have ranks $1, 2, 6, dots, 2 dot 3^(k - 1)$, with sum $3^k$, the number of signs.
]

For the tripod, part 4 has two factors, one for $+$ and one for the pair of signs $-$ and $|$ that the mirror exchanges. For nine signs there are three factors. They match the three classes of nine signs found in the original paper: $+$ alone, the pair $-$ and $|$, and the six new signs.

It is important to see where the content lies. Once @thm-linear is known, the K-theory of $T_A$ depends only on the group $A$, and parts 2 to 4 translate known theorems about the groups $ZZ_(3^k)$ and $inf3$. What is special to these numbers is that their addition is too rigid to contribute anything beyond the signs. With that input, the tower that makes flat equations solvable (@cor-closure) is also the one whose K-theory becomes complex K-theory, and the correspondence between levels and groups of symmetries in @prop-galois reappears as the Galois theory of the $K(1)$-local sphere.

#remark(name: [Magnitudes without topology])[
  If $RR$ is taken as a discrete group, then $K_1$ becomes the abelianisation $ZZ slash 2 plus.o TT$ of $TT wreath Sigma_infinity$. The determinant of a monomial matrix is the sign of its permutation together with the product of its entries.
]

= What topology sees <topology>

The spaces attached to $T$ itself are simple, but two of them carry information.

#proposition(name: [Spaces attached to $T$])[
  + $T$ is contractible, and $TT$ is homotopy equivalent to three points.
  + The one-point compactification of $T$ is a graph with two vertices, $0$ and $infinity$, and three edges. Its fundamental group is free on two generators. Fusion by $-1$ rotates it, and makes its first homology a module isomorphic to the Eisenstein integers $ZZ[ww]$.
  + The space of ordered pairs of different points of $T$ is homotopy equivalent to a circle. On $N$ rays it is equivalent to a graph with first Betti number $N^2 - 3N + 1$ if $N >= 3$. On the real line it has two components.
] <prop-topology>
#st(new: true, note: [part 3 is a known type of computation @ghrist])
#proof[
  Parts 1 and 2 are immediate; the homology of the graph is the kernel of the sum $ZZ^3 -> ZZ$ with the cyclic action, which is $ZZ[ww]$. For part 3, cut the space along the sets where one of the points is $0$. The remaining regions are contractible: $N (N - 1)$ with the points on different rays, and $2 N$ with both on one ray, in one of two orders. There are $2N$ cuts, also contractible, given by which point is $0$ and which ray holds the other. The cut with $x = 0$ and $y$ on the ray $j$ borders $N$ regions: $x$ on one of the other $N - 1$ rays, and $x$ on the ray $j$ with $x < y$. So the space is equivalent to a graph with $N(N - 1) + 2N + 2N$ vertices and $2 N^2$ edges, whose Euler characteristic is $3N - N^2$. For $N >= 3$ it is connected.
]

Part 3 has an elementary meaning. Two different real numbers cannot change places without meeting. Two different triaxial numbers can: one of them waits on the third ray while the other passes. Order is lost at the branch point, and this is the same phenomenon that makes combination non-associative there.

== Definability

The order along the rays, on the other hand, is encoded in combination alone.

#proposition(name: [What combination defines])[
  + For $a eq.not 0$, the numbers $a$ and $b$ lie on the same ray with $m_a < m_b$ if and only if $b cm x = a$ has exactly two solutions. So the relation of lying on one ray and the order on each ray can be defined from $cm$ in first-order logic.
  + The first-order theory of $(T, cm, fu)$ with real magnitudes is decidable. With rational magnitudes it is undecidable.
] <prop-logic>
#st(new: true, note: [from @prop-sep and cited theorems])
#proof[
  Part 1 is @prop-sep. For part 2, $T$ can be interpreted in the ordered field $RR$, whose theory is decidable by Tarski's theorem @tarski. For rational magnitudes, $+1$ is definable as the identity of fusion, so by part 1 the ray of $+$ is definable. On it, combination and fusion are the addition and multiplication of positive rationals. By Julia Robinson's theorem @robinson the integers are definable there, and the theory is undecidable.
]

#remark(name: [Hyperfields])[
  One might hope to repair associativity by letting sums take several values. This cannot be done while keeping $cm$ and the usual axioms. In a hyperfield every element has exactly one opposite, but $0 = +1 cm -1 = +1 cm |1$ would give $+1$ two of them.
]

= Open problems <open>

+ *Zeros.* Prove or refute @conj-tripod. What is the order of growth of $Z_N (n)$ in $N$, between $(N - 1) n$ and $(N - 1)^2 n$?
+ *Low degrees on many rays.* For odd $N$ the proof of @thm-allN starts at the smallest prime factor. Does $Z_N (n) = (N - 1) n$ hold for a prime $N$ and all $n < N$? A search for $N = 5$ and $n = 4$ found nothing larger.
+ *Effective solutions.* @thm-fta gives a solution whose sign has a denominator of at most $3^(v + d)$, where $3^d$ is the largest denominator among the signs of the coefficients and of $c$, and $3^v$ is the largest power of $3$ dividing $n$. Is there a good theory of all solutions, for instance a flat analogue of the resultant?
+ *The other sum.* Which of these results hold for $beta$ in place of the flat sum? The rule is not compatible with the plane, but it is the one that probability theory uses.
+ *Semigroups with other identities.* @thm-nomonoid excludes an identity at the branch point. Which continuous associative operations on $T$ with identity $+1$ exist besides fusion?

// =====================================================================================================
#part("", [Appendices], [The status of every statement, the changes from the original paper, and credits.])
#in-appendix.update(true)
#counter(heading).update(0)
#set heading(numbering: "A.1")

= Status of every statement <appendix-status>

#super(sym.dagger) refers to `lean/Triaxial.lean`, or to `lean/Hedgehog.lean` for names with that prefix, and #super(sym.dagger.double) to `lean/Beyond.lean`. "Original" is the number of the corresponding statement in `paper/triaxial.typ`. An empty Lean column means that the statement is proved in the text only. This table is generated from the document.

#context {
  let rows = query(<st>).map(m => {
    let loc = m.location()
    let f = query(selector(figure.where(kind: "thm")).before(loc)).last()
    let fl = f.location()
    let v = m.value
    let mono(s) = s.split(" ").map(x => raw(x)).join([, ])
    let num = numbering("1.1", counter(heading).at(fl).first(), counter(figure.where(kind: "thm")).at(fl).first())
    (
      link(fl)[#f.supplement #num],
      if f.caption != none { f.caption.body } else [],
      {
        if v.c != "" [#super(sym.dagger)#mono(v.c)]
        if v.c != "" and v.b != "" { linebreak() }
        if v.b != "" [#super(sym.dagger.double)#mono(v.b)]
      },
      if v.new and v.old == "" [new] else if v.new [new; #v.old] else [#v.old],
      v.note,
    )
  })
  set text(size: 0.72em)
  set par(justify: false)
  // tables do not break across pages in this style, so the rows are set in groups
  for group in rows.chunks(9) {
    table(
      columns: (19%, 19%, 27%, 11%, 24%), align: left, inset: 3.6pt, stroke: 0.4pt + luma(190),
      table.header([*statement*], [*name*], [*Lean*], [*original*], [*remarks*]),
      ..group.flatten(),
    )
    v(-0.5em)
  }
}

= Changes from the original paper <appendix-changes>

== Corrections

+ *Conjecture 13.1 is false* for every $N >= 3$ (@thm-eight, @thm-allN). The accompanying statement that a search "finds flat polynomials with exactly $2n$ nonzero zeros for every degree $n <= 7$, and none with more" describes the search correctly, but larger counts exist for every $n$ from $3$ to $7$ (@tab-zeros).
+ *Section 7* says that "the only map turning combination into fusion is the constant map with value $+1$". The constant map $0$ is a second one, since $0 fu 0 = 0$. The Lean theorem `no_exponential` assumes that the values are nonzero. @cor-noexp gives the complete statement.
+ *The uniqueness of fusion* is sketched in Section 5, and the paper says that it is a sketch. @thm-mult and @cor-fusion complete it. They also show that distributivity is needed on both sides.
+ *The extent of the formal verification.* The abstract says that most results are formally verified. Of the $50$ theorems, propositions, lemmas and corollaries, $24$ carry a dagger, and two more (8.2 and 8.3) are proved in `lean/Hedgehog.lean`, so the share is about half. None of the $17$ statements in the two companion papers carries a dagger, although `lean/Plane.lean` proves basic facts about the Eisenstein integers. Among those not formalised are Mirabelle's theorem, the bracket gap, the maps preserving combination, the any-constant theorem and the bounds on zeros. The audit that accompanies this edition, `AUDIT.md`, describes what each Lean file proves.

== What moved

#{
  set text(size: 0.88em)
  set par(justify: false)
  table(
    columns: (1fr, 1.25fr), align: left, inset: 5pt, stroke: 0.5pt + luma(180),
    table.header([*original*], [*here*]),
    [Sections 2–5: numbers, combination, separation, fusion], [@tripod to @rigidity, organised around the plane and the fold; the tables of cases are shortened to @prop-sep],
    [Section 6: powers, roots, logarithms], [end of @tripod, and @tower],
    [Section 7: no exponential function], [@obstructions, together with Mirabelle's theorem],
    [Section 8: nine signs, the tower, Galois groups, primes], [@tower],
    [Section 9: golden, plastic, any constant, $k$-nacci], [@constants, derived from one theorem],
    [Section 10: the flat exponential], [@flatexp, derived from the fold],
    [Sections 12 and 13: equations, zeros, conjectures], [@fta and @zeros; the table "Conjectures from elsewhere" is left out, because it is not used and its entries on recent announcements will date quickly],
    [Section 11: sign tables; Section 14: surreal magnitudes and three-player games], [not repeated; they are independent of the rest and remain in `triaxial.typ`],
    [`planar.typ`, `constants.typ`: lattices, codes, further constants], [not repeated],
  )
}

= Credits

The system, its vocabulary and the results without a star are due to the |Pleccation Hub community. The original paper, edited by Leon from work by Otoor, Elisia, Bravodius, Leppy, Olivia Maxwell, k, Mirabelle, luna, maya, Lepanem, Benhide, Choco, Onzé, Vandell, Bivec2860 and others, gives detailed credits. In particular, combination and fusion are Otoor's @otoor, the hedgehog metric, the non-expansive characterisation and the Onze–Hong method for additive maps are in Elisia's write-up @ellie, the cube roots $eta$ and $mu$ are Bravodius's @bravodius, the theorem on continuous addition is Mirabelle's @mirabelle, the rule behind $beta$ is Leppy's, and the exponential wave was studied by Olivia Maxwell @olivia.

The results marked with a star, their Lean proofs and the reorganisation are the work of Claude, an AI model made by Anthropic. The statements that carry a double dagger have been checked by Lean. The other new proofs, in particular those of @thm-allN, @thm-tripod-zeros and @thm-ktheory, have not been reviewed by a mathematician, and readers are invited to check them.

#bibliography(("triaxial.bib", "beyond.bib"), title: [References])
