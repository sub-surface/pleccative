// =====================================================================================================
//  Triaxial arithmetic: numbers on three axes.  A community document (|Pleccation Hub).
//
//  Built from Otoor's draft "An analysis of triaxial arithmetic", Ellie's "A dive into pleccatives",
//  BravoReturns's eta and mu, Leon's tables, Olivia's flat sum, k's assimilation, and the Discord. The plane has its own document: planar.typ.
//
//  Every "✓ Lean" tag is proved in lean/Triaxial.lean; tools/triaxial_cert.py checks the citations both ways
//  and writes the certificate printed at the end. Every table, number and picture is computed from the
//  definitions, so none can be mistyped.
//
//  Compile:  typst compile triaxial.typ
// =====================================================================================================

#import "triaxial-lib.typ": *

#set text(size: 17pt)
#set page(height: auto, margin: 1.6cm)
#set par(first-line-indent: 1.5em, linebreaks: "optimized", justify: false)
#set enum(indent: 1.5em)
#set list(indent: 1.5em)
#set heading(numbering: "1.")
#set page(numbering: "1", number-align: center)
#show heading.where(level: 1): it => {
  if it.numbering != none {
    pagebreak(weak: true)
    v(0.4em)
    grid(columns: (1fr, auto), align: (left + bottom, right + bottom), it,
      link(<contents>, text(size: 10pt, fill: luma(150))[↑ contents]))
    v(0.2em)
  } else { it }
}

#let part(num, title, blurb) = {
  pagebreak(weak: true)
  v(3em)
  align(center, block(width: 85%, {
    text(size: 13pt, fill: luma(130), tracking: 0.25em)[PART #num]
    v(-0.2em)
    show heading: set text(size: 30pt)
    heading(level: 1, numbering: none, outlined: true, bookmarked: true, title)
    v(0.3em)
    line(length: 30%, stroke: 0.8pt + luma(170))
    v(0.3em)
    text(size: 14pt, fill: luma(90), style: "italic", blurb)
  }))
  v(2em)
}
#show outline.entry.where(level: 1): it => if it.element.numbering == none { v(0.6em); text(fill: luma(100), size: 0.8em, tracking: 0.12em, upper(it.element.body)) } else { it }
#let smash = $bar.o$   // k's assimilation
#let ok(body) = body   // a plain paragraph (no box): results that are settled
#let ellie(body) = callout("✎ Ellie's proof.", rgb("#8C6D46"), body)

#align(center)[
  #text(size: 30pt)[*Triaxial arithmetic*] \
  #v(2pt)
  #text(size: 14pt)[Numbers on three axes: a community document of |Pleccation Hub] \
  #text(size: 12pt, fill: luma(90))[Otoor · Ellie · BravoReturns · Leon · luna · Olivia · k · and the Discord]
]

#v(0.6em)
#outline(depth: 1, title: [Contents]) <contents>

#heading(level: 2, numbering: none, outlined: false)[Who did what]

The definitions of the operations and the first proofs are *Otoor's* ("An analysis of triaxial arithmetic"). The geometric picture, combination as twice a midpoint, distance along the tripod, and the theorems that *combination and fusion are forced* are *Ellie's* ("A dive into pleccatives", 2–6/12/26). $eta$ and $mu$ are *BravoReturns's*, with *luna* and *Leon* on their powers and Otoor on the fractional signs. The tables are *Leon's*. The flat sum and its bracket gap are *Olivia's* and *kurbusmax's*; *k*'s assimilation question (named by *Vandell*), *Mirabelle's* theorem and *Claud's* picture of the tug of war are in @combination. Everything marked #lean("cm_comm") is proved in `lean/Triaxial.lean` (see the certificate at the end); #text(fill: rgb("#8C6D46"))[*✎ Ellie's proof*] marks a proof written by Ellie and checked numerically, not yet in Lean; #text(fill: rgb("#1F5FFF"))[*◇ Proposal*] marks ideas not yet agreed; #text(fill: rgb("#8E44AD"))[*? Open question*] marks what nobody knows. The plane (where $pi$ and Euler live) has its own document, `planar.typ`.

#heading(level: 2, numbering: none, outlined: false)[The whole document in one picture]

A triaxial number is $0$, or a *sign* ($+$, $-$ or $|$) and a *magnitude* (a positive real number), in Otoor's words. The rest is three ingredients, a bridge, and two walls:

#block(stroke: 1pt + luma(170), inset: 12pt, radius: 4pt, width: 100%, text(size: 14pt)[
- *The tripod.* Three rays meet at $0$; the distance between two numbers is measured along the rays (@tripod).
- *Combination* is *twice the midpoint* along the tripod: a tug of war. It is the only sensible addition there, and brackets matter in it exactly when three different rays pull at once (@combination, @separation).
- *Fusion* adds signs and multiplies magnitudes. It is the only multiplication compatible with combination, and under it the nonzero numbers are just $ZZ_3 times RR$ (@fusion, @powers).
- *The bridge:* fusing by any nonzero number is a symmetry of combination (distributivity). That is why Fibonacci, Binet's formula and the plastic number work on the axes (@constants).
- *Wall 1:* combination has no shadow in any group, so no $exp$ or $ln$ can turn $cm$ into $fu$. *Wall 2:* with finitely many signs a magnitude can never become a sign, so powers of positive numbers stay positive (@walls). Past the walls lies the plane (`planar.typ`).
- *Two dials.* The signs can grow ($3 -> 9 -> 27 -> dots$, the Prüfer group, @eta) and the magnitudes can grow (from the real numbers to the surreal numbers, @surreal), independently.
])

And almost every result is *the three-armed copy of a real-line fact*:

#figure(
  text(size: 13pt, table(
    columns: (auto, 1fr, 1fr), inset: 5pt, align: (left, left, left),
    table.header([], [*real line*: 2 signs], [*axes*: 3 signs]),
    [addition], [twice the midpoint on a line], [twice the midpoint on a tripod],
    [brackets], [don't matter], [matter when three rays pull],
    [forgets the sign], [squaring], [cubing],
    [needs a new number], [$sqrt(-1) = i$: 4 directions], [$root(3, -1) = eta$: 9 directions],
    [fusing by $-1$], [turns the line half a turn], [turns the tripod a third of a turn],
    [all the new signs], [$i, sqrt(i), dots$: turns $k slash 2^n$, dyadic], [$eta, root(3, eta), dots$: turns $k slash 3^n$, triadic],
    [golden equation], [$x^2 = x + 1$: $phi, psi$, one per side], [$x^3 = x cm 1$: $rho, -kappa, |kappa$, one per ray],
    [its sequence], [Fibonacci], [Padovan],
  )),
  caption: [The Rosetta table: the same ideas with two arms and with three.],
) <rosetta>

// =================================================================

#part("I", [The triaxial numbers], [The tripod, the four operations, powers and logarithms, and the two walls that stop the tripod from being a field.])

= Numbers on the tripod <tripod>

A triaxial number is either $0$ or a pair $(sg, m)$: a *sign* $sg$ and a *magnitude* $m > 0$. The signs are the numbers $0, 1, 2$ added mod 3, the group $ZZ_3$:

#align(center, text(size: 14pt, table(columns: 5, inset: 6pt, align: center,
  table.header([*sign*], [*fusing by it turns*], [*as a number*], [*Otoor*], [*Ellie*]),
  table.cell(fill: tint.at(0))[$+$], [$0$], [$0$], [$+$, positive], [$e$, the identity],
  table.cell(fill: tint.at(1))[$-$], [$1 slash 3$], [$1$], [$-$, negative], [$q$],
  table.cell(fill: tint.at(2))[$|$], [$2 slash 3$], [$2$], [$|$, pleccative], [$p$],
))) #lean("ANum", "Sign", "pOne", "mOne", "bOne")

*Why mod 3?* A sign is not a rotation: $-3$ is simply a negative number, and $|3$ simply a pleccative one. But *fusing* by a sign turns the whole tripod: fusing by $-1$ moves every ray one place round, $+ -> - -> | -> +$, a third of a full turn, just as multiplying by $-1$ turns the real line half a turn. Adding signs mod 3 is that picture written as arithmetic, and it is the only way to do it (@fusion).

$0$ has no sign: there is one $0$, not three. Two numbers are equal when both are $0$, or their signs and magnitudes agree. We write $+3$, $-2$, $|4$, and $|x|$ for the magnitude of $x$. #lean("size")

*Distance* is measured along the tripod (Ellie): on one ray it is the gap; on different rays the path goes through $0$.
$
d(x, y) = cases(|m_x - m_y| & "same ray", m_x + m_y & "different rays"), quad quad d(0, x) = |x|.
$
#lean("tdist", "tdist_mk_mk")

#figure(
  doodle(size: 240, unit: 24, pts: (
    (armxy(0, 3), $+3$, COL.at(0)), (armxy(1, 2), $-2$, COL.at(1)), (armxy(2, 4), $|4$, COL.at(2)), ((0, 0), $0$, black),
  ), segs: (((0, 0), armxy(0, 3), 3pt + COL.at(0).lighten(50%)), ((0, 0), armxy(1, 2), 3pt + COL.at(1).lighten(50%)))),
  caption: [The tripod. The distance from $+3$ to $-2$ is $5$: the path runs through $0$.],
)

#aside[*It already has a name.* Mathematicians call a set of rays glued at one point a *hedgehog* (each ray is a spine), and this distance the *British Rail metric*: every journey between two lines goes through London. The tripod is the hedgehog with three spines; the real line is the one with two. Almost everything below works on a hedgehog with any number of spines, and we'll say so when it matters.]

// =================================================================

= Combination <combination>

== Twice the midpoint

To combine $x$ and $y$, walk along the tripod from $x$ to $y$, stop halfway, and double (Ellie):
$
x cm y = 2 dot "midpoint"(x, y).
$
#lean("cm", "half", "half_cm_midpoint") Written out case by case, this is Otoor's tug of war: same sign, magnitudes add; different signs, the bigger wins by the difference; equal magnitudes on different rays cancel:
$
(sg_a, m_a) cm (sg_b, m_b) = cases(
  (sg_a, m_a + m_b) & "if" sg_a = sg_b,
  (sg_a, m_a - m_b) & "if" sg_a eq.not sg_b "and" m_a > m_b,
  (sg_b, m_b - m_a) & "if" sg_a eq.not sg_b "and" m_a < m_b,
  0 & "if" sg_a eq.not sg_b "and" m_a = m_b,
)
$
and $x cm 0 = 0 cm x = x$.

#figure(
  doodle(size: 250, unit: 15, reach: 7, pts: (
    (armxy(0, 5), $+5$, COL.at(0)), (armxy(2, 7), $|7$, COL.at(2)), (armxy(2, 1), $"midpoint"$, luma(90)), (armxy(2, 2), $+5 cm |7 = |2$, black),
  ), segs: (((0, 0), armxy(0, 5), 3pt + COL.at(0).lighten(40%)), ((0, 0), armxy(2, 7), 3pt + COL.at(2).lighten(40%)))),
  caption: [$+5$ and $|7$ are $12$ apart along the tripod; halfway is $|1$; doubled, $|2$. The tug of war: $|$ wins by $2$.],
)

Combination is commutative, $0$ is its identity (and one example is enough: if $a cm e = a$ for a single $a eq.not 0$ then $e = 0$), and scaling every magnitude by $t > 0$ scales the result. #lean("cm_comm", "zero_isIdentity", "cm_eq_self", "zero_cm", "cm_zero")

== When brackets matter

On one ray, combination is adding magnitudes, and brackets don't matter. #lean("cm_assoc_same_sign") On two rays it is the real line, with one ray as $+$ and the other as $-$, so brackets don't matter there either. #lean("cm_assoc_two_rays") With three rays they do:
$
(+1 cm |1) cm -1 = 0 cm -1 = -1, quad quad +1 cm (|1 cm -1) = +1 cm 0 = +1.
$
#lean("cm_not_assoc") Ellie found *exactly* when. Put one number on each ray, $a$ first, $b$ in the middle, $c$ last:
#theorem[Exactly when brackets matter][$(a cm b) cm c = a cm (b cm c)$ exactly when the middle one outweighs the other two together: $|b| >= |a| + |c|$.] #lean("assoc_three_rays")

How far apart the two answers land is $2 max(0, min(|a|, |b|, |c|, |a| + |c| - |b|))$ (Ellie; checked numerically). And brackets *have* to matter, for a reason that has nothing to do with the details: every number has *two* opposites ($+1 cm -1 = +1 cm |1 = 0$), and with brackets that don't matter an opposite would be unique. #lean("inverse_unique", "IsIdentity", "identity_unique")
#proof[If $x cm y = x cm z = 0$ and brackets didn't matter, then $y = y cm (x cm z) = (y cm x) cm z = z$.]

*Can a cleverer operation fix the brackets?* k's paper "On Assimilation" (the name is Vandell's) looks for an operation $smash$ with $a cm (b cm c) = (a cm b) smash c$. Part of it is right: when $a$ outweighs $b$ and $b$ outweighs $c$, on three rays, the answer is $(a cm b) se c$: *separating* $c$ undoes the cancellation the brackets caused. #lean("k_case_one") But no operation can do it in general, because $a cm b$ forgets too much. Take $c = |1.5$:
$
+1 cm (-1 cm |1.5) = +0.5, quad quad +2 cm (-2 cm |1.5) = +1.5,
$
yet $+1 cm -1 = +2 cm -2 = 0$ in both. Same inputs to $smash$, different answers. #lean("no_assimilation") (So the defect formula above, which uses all three magnitudes, is the right shape of answer. In k's second case, sub-case 2, the step "$a cm b = (sg_a, m_a - m_b)$" needs $m_a >= m_b$, which fails there: $+1 cm (-3 cm |2.5) = +0.5$, but $(+1 cm -3) se |2.5 = -4.5$.)

== Adding many numbers at once: the flat sum

If brackets matter, how should $+3$, $|5$ and $-4$ be added? Two at a time, every order gives a different answer:
$
(+3 cm |5) cm -4 = |2 cm -4 = -2, quad quad +3 cm (|5 cm -4) = +3 cm |1 = +2.
$
The community's cure is the *flat sum*, written with square brackets: *total the magnitudes on each sign, take the smallest total away from all three, and let the other two pull.* For $+3, |5, -4$ the totals are $3, 4, 5$ on $+, -, |$; taking $3$ away leaves $0, 1, 2$, and $|$ wins by $1$:
$
[+3, |5, -4] = |1.
$
A third answer, one for each sign! But this one never depends on the order, because it looks at everything at once; on one or two rays it is just $cm$. Another: $[+10, -2, |5] = +5$ (totals $10, 2, 5$). Olivia and kurbusmax use the convention that a sum written *without* brackets, $x cm y cm z$, means the flat sum, and brackets mean "combine these first". (Checked by `code/axial_check.py`; in `lean/Axial.lean` as the fair sum.)

#theorem[The bracket gap (Olivia)][Take three nonzero numbers on the three different rays. *Every* way of bracketing them lands at distance *exactly* the smallest of the three magnitudes from the flat sum.]
#proof[Call the magnitudes $A >= B >= C$, on rays $a, b, c$; the flat sum is $A - B$ on ray $a$. Combine $a$ and $b$ first: $A - B$ on $a$ meets $C$ on $c$, leaving $A - B - C$ on $a$ (distance $C$) or $C - (A - B)$ on $c$ (distance $(A - B) + C - (A - B) = C$, through $0$). Combine $b$ and $c$ first: $B - C$ on $b$ meets $A$, leaving $A - B + C$ on $a$ (distance $C$). Combine $a$ and $c$ first: $A - C$ on $a$ meets $B$, leaving $A - B - C$ on $a$ or $B - A + C$ on $b$, at distance $C$ either way.]

Olivia found the bound ("at most the smallest magnitude"); the proof shows it is always exact. It fits Ellie's rule: two bracketings both sit at distance $C$ from the flat sum, so they are at most $2C$ apart, and they agree exactly when the middle number outweighs the other two.

*The last word wins.* Claud drew the tug of war for three numbers on the three rays, each point coloured by the ray the answer lands on, and the picture came out lopsided. The reason: combining two numbers first leaves only their *difference*, which is usually small, so the number combined *last* usually wins. With magnitudes picked at random between $0$ and $1$, the last one wins with probability exactly $2 slash 3$, and two bracketings agree with probability $1 slash 6$, the chance that the middle magnitude is at least the other two together. (Computed exactly and checked on 200,000 random triples.) So *the order of a sum is a strategy*, which is one more reason to add three or more numbers flat.

*Mirabelle's theorem.* Mirabelle reached the brackets wall from another side, without asking for opposites in advance: no *continuous* two-at-a-time rule that adds magnitudes along each ray can make brackets never matter. Continuity forces every number to have an opposite on both other rays, and then the argument above applies. (A full written proof would be welcome; in Lean: open.)

== Combination is forced

#ellie[*Combination never stretches distances*: $d(x cm z, y cm z) <= d(x, y)$. On the two rays holding $z$ it is a translation; otherwise use the triangle inequality through $z$. *And it is the only such addition*: any operation that adds magnitudes normally along each ray and never stretches distances (in each argument) is $cm$. Taking $y$ on another ray, the answer $s$ must satisfy $d(x, s) <= |y|$ and $d(s, y) <= |x|$ with $d(x, y) = |x| + |y|$, so both are equalities, and the only such point is the one in the table above. (Numerically checked on 100,000 random cases; in Lean: open.)]

So the tug of war isn't a choice: once magnitudes add along a ray and nothing is stretched, it is the only addition on the tripod.

// =================================================================

= Separation <separation>

Separation undoes combination by *solving the equation* (Otoor; Ellie):
$
a se b := {x : b cm x = a}.
$
#lean("se", "mem_se") With the zero cases first:
$
a se b = cases(
  {a} & "if" b = 0,
  "the two opposites of" b & "if" a = 0 eq.not b,
  {(sg_a, m_a + m_b)} & "if" sg_a eq.not sg_b,
  {(sg_a, m_a - m_b)} & "if" sg_a = sg_b "and" m_a > m_b,
  {0} & "if" a = b,
  "the two opposites of" (sg_b, m_b - m_a) & "if" sg_a = sg_b "and" m_a < m_b.
)
$
#lean("se_zero_right", "se_zero_left", "two_opposites", "se_diff", "se_same_gt", "se_self", "se_same_lt") So *separation always has one or two answers*, never zero and never three. #lean("se_nonempty", "se_ncard_le_two")

*Separation measures distance* (Ellie): every answer of $a se b$ has magnitude $d(a, b)$. The direction may be ambiguous; the magnitude never is. That is because combining with $z$ moves a number exactly $|z|$ along the tripod. #lean("size_of_mem_se", "tdist_cm_left")

#figure(
  pair(
    labelled[$|1 se |2 = {+1, -1}$][#doodle(size: 200, unit: 28, reach: 2, pts: (
      (armxy(2, 2), $b$, COL.at(2)), (armxy(2, 1), $a$, COL.at(2)),
      (armxy(0, 1), $+1$, COL.at(0)), (armxy(1, 1), $-1$, COL.at(1)),
    ))],
    labelled[where $a se |2$ has two answers][#doodle(size: 200, unit: 28, reach: 2, pts: (
      (armxy(2, 2), $b = |2$, COL.at(2)), ((0, 0), $a = 0$, black),
    ), segs: (((0, 0), armxy(2, 2), 6pt + rgb("#D9822B").lighten(30%)),))],
  ),
  caption: [Left: two different numbers pull $|2$ back to $|1$, both of magnitude $1 = d(|1, |2)$. Right: for $b = |2$, every $a$ on the orange stretch (from $0$ up to, not including, $|2$) has *two* answers.],
)

*Why not "add the negative"?* Every number has two opposites, so "the negative" is a set: $N(x) = {y : x cm y = 0}$, and $N(+2) = {-2, |2}$. Adding it can give a wrong extra answer: $-3 cm N(+2) = {-5, -1}$, but only $-5$ solves $+2 cm x = -3$. Ellie showed this happens *exactly when $a$ and $b$ are nonzero on different rays*; otherwise the two methods agree. Nor can one opposite be picked as "the negative": pairing off three rays two by two is impossible, so some number's negative's negative would not be itself.

// =================================================================

= Fusion and diffusion <fusion>

== Fusion: add the signs, multiply the magnitudes

$
(sg_a, m_a) fu (sg_b, m_b) := (sg_a + sg_b, m_a m_b), quad quad 0 fu x = x fu 0 = 0.
$
#lean("fu", "fu_zero", "zero_fu") Fusion is commutative and associative, $+1$ is its identity, and every nonzero number has exactly one inverse, $(-sg, 1 slash m)$; *diffusion* $a fi b = a fu b^(-1)$ undoes it ($b eq.not 0$). #lean("fu_comm", "fu_assoc", "pOne_isIdentity", "inv", "fu_inv", "inv_unique", "fi", "fi_fu", "fi_eq_fu_inv") Note $-1 fu -1 = |1$, not $+1$: squaring $-1$ turns it a further third of a turn. #lean("mOne_sq")

#pair(otable($fu$, (a, b) => a + b), otable($fi$, (a, b) => a - b))

== Fusion is a symmetry of combination

#theorem[Distributivity (Otoor)][$a fu (b cm c) = (a fu b) cm (a fu c)$ and $(a cm b) fu c = (a fu c) cm (b fu c)$; the same over separation (as sets, for $a eq.not 0$); and diffusion distributes on the right.] #lean("fu_cm", "cm_fu", "fu_se", "fi_cm", "inv_fu_fu")

The reason in one line: fusing by $a$ turns the whole tripod by $sg_a$ and stretches it by $m_a$, which keeps "same ray or not" and "which is bigger", so every tug of war comes out the same. Diffusion is *not* left-distributive: $+1 fi (+1 cm +1) = +1 slash 2$, but $(+1 fi +1) cm (+1 fi +1) = +2$. #lean("fi_not_left_distrib")

#figure(
  pair(
    labelled[before: $b = +3$, $c = |1$][#doodle(size: 190, unit: 15, reach: 6, pts: (
      (armxy(0, 3), $b$, COL.at(0)), (armxy(2, 1), $c$, COL.at(2)), (armxy(0, 2), $b cm c$, black),
    ))],
    text(size: 22pt)[$limits(arrow.long)^(fu -2)$],
    labelled[after fusing by $-2$][#doodle(size: 190, unit: 15, reach: 6, pts: (
      (armxy(1, 6), $-6$, COL.at(1)), (armxy(0, 2), $+2$, COL.at(0)), (armxy(1, 4), $-4$, black),
    ))],
  ),
  caption: [Fusing by $-2$ turns the whole picture a third of a turn and doubles every magnitude, so the tug of war comes out the same: $-6 cm +2 = -4 = -2 fu (+3 cm |1)$.],
)

== Fusion is forced

#ellie[*Every map that preserves combination* is $0$, or "scale every magnitude by $c > 0$ and rearrange the three rays" (one of the $6$ rearrangements). And so *every associative, nonzero multiplication that distributes over combination is fusion*, up to which ray is the identity and a scale: multiplying by a fixed number must scale and rearrange; associativity makes the rearrangements a group of three; every group of three is a turn. *The only maps preserving both operations* are the identity and the *mirror* (swap $-$ and $|$).] #lean("mirror", "mirror_cm", "mirror_fu")

So Otoor's fusion is not one choice among many: it is *the* multiplication of the tripod.


// =================================================================

= Powers, roots and logarithms <powers>

== Whole-number powers

A power is repeated fusion (Otoor), and negative powers are powers of the inverse:
$
a^0 = +1, quad a^(n+1) = a^n fu a, quad a^(-n) = +1 fi a^n.
$
So $a^n = (n sg_a, m_a^n)$: *multiply the sign by $n$ (mod 3), raise the magnitude to the $n$*. The usual laws hold:
$
a^(p+q) = a^p fu a^q, quad a^(p q) = (a^p)^q, quad (a fu b)^n = a^n fu b^n.
$
#lean("zpow", "zpow_succ", "zpow_one", "zpow_zero", "zpow_add", "zpow_neg", "zpow_mul", "fu_zpow", "zpow_sign_add_three")

#example[*$(-2)^5$, two ways.*
  + By the rule: sign $5 times 1 = 5 = 2$ (mod 3), so $|$; magnitude $2^5 = 32$. Answer: $|32$.
  + By repeated fusion: $-2$, then $|4$, then $+8$, then $-16$, then $|32$. ✓
]
#example[*$(|3)^(-2)$.* Sign $-2 times 2 = -4 = 2$ (mod 3), so $|$; magnitude $3^(-2) = 1/9$. Answer: $|1/9$. Check: $(|3)^2 = -9$, and $+1 fi -9 = (0 - 1, 1/9) = |1/9$. ✓]

Here is Otoor's table made horizontal, so the pattern shows: the powers of $+2$, $-2$, $|2$ from $n = -2$ to $8$.

#{
  let ns = range(-2, 9)
  let mag(n) = if n >= 0 { $#calc.pow(2, n)$ } else { $1/#calc.pow(2, -n)$ }
  set text(size: 12pt)
  align(center, table(
    columns: (auto,) + (33pt,) * ns.len(), align: center + horizon, inset: (x: 2pt, y: 7pt),
    [$n$], ..ns.map(n => [$#n$]),
    ..range(3).map(s => ([$(#signs.at(s) 2)^n$],) +
      ns.map(n => table.cell(fill: tint.at(mod3(n * s)))[$#signs.at(mod3(n * s)) #mag(n)$])).flatten(),
  ))
}

Two facts about $ZZ_3$ explain the whole table: $3 = 0$, so *every cube is positive* #lean("cube_sign"); and $2 = -1$, so *squaring swaps $-$ and $|$*, giving a square the sign of the inverse #lean("zpow_two_sign").

== Why there is no $exp$ or $ln$ of the usual kind

Otoor's draft tried $a^b = exp(b ln a)$ with $exp$ a series. Two things stop it. A logarithm that turns fusion into combination *can't see the sign*: $ln(-2) = ln(+2) = ln(|2)$ (picture). #lean("log_forgets_sign") And no rule at all turns combination into fusion except the constant $+1$, because combination has no shadow in any group (@walls). #lean("no_exponential") What does work is to take the logarithm *beside* the sign:

#figure(
  box(width: 400pt, height: 210pt, {
    place(top + left, doodle(size: 210, unit: 30, reach: 2, pts: (
      (armxy(0, 2), $+2$, COL.at(0)), (armxy(1, 2), $-2$, COL.at(1)), (armxy(2, 2), $|2$, COL.at(2)),
    )))
    let P(k) = ((105 + 2 * 30 * calc.cos(ANG.at(k))) * 1pt, (105 - 2 * 30 * calc.sin(ANG.at(k))) * 1pt)
    for k in range(3) { place(top + left, line(start: P(k), end: (330pt, 105pt), stroke: (paint: luma(140), dash: "dashed", thickness: 0.8pt))) }
    place(top + left, dx: 330pt - 4pt, dy: 105pt - 4pt, circle(radius: 4pt, fill: black))
    place(top + left, dx: 340pt, dy: 95pt, text(size: 13pt)[$ln$ of all three])
  }),
  caption: [What goes wrong with a triaxial $ln$. If $ln(a fu b) = ln a cm ln b$, then $ln(+1) = 0$, and $ln(-1)$ must be $0$ too: otherwise $ln(|1) = ln(-1) cm ln(-1)$ doubles it, and $ln(+1) = ln(|1) cm ln(-1)$ triples it, which isn't $0$. So $ln$ can't see the sign.],
)

== The logarithm and exponent pairs

#ok[*A logarithm that keeps the sign.* Don't make $ln a$ a triaxial number; keep the sign *beside* it:
$
log a := (sg_a, ln m_a) quad "(a sign in" ZZ_3 "and an ordinary real number)".
$
Fusion becomes adding, powers become multiplying, nothing is lost, and every pair is the log of something. #lean("lg", "lg_fu", "lg_zpow", "lg_inj", "lg_surj")]

#figure(
  box(width: 430pt, height: 150pt, {
    let x0 = -0.4
    let x1 = 2.2
    let X(x) = 40pt + (x - x0) / (x1 - x0) * 370pt
    let Y(k) = (25 + k * 45) * 1pt
    for k in range(3) {
      place(top + left, line(start: (40pt, Y(k)), end: (420pt, Y(k)), stroke: 1.4pt + COL.at(k)))
      place(top + left, dx: 14pt, dy: Y(k) - 10pt, text(fill: COL.at(k), size: 16pt, signs.at(k)))
    }
    place(top + left, line(start: (X(0), 8pt), end: (X(0), Y(2) + 10pt), stroke: (paint: luma(150), dash: "dashed", thickness: 0.6pt)))
    place(top + left, dx: X(0) - 18pt, dy: Y(2) + 12pt, text(size: 10pt, fill: luma(100))[magnitude 1])
    let dot(k, x, lab) = {
      place(top + left, dx: X(x) - 4pt, dy: Y(k) - 4pt, circle(radius: 4pt, fill: COL.at(k)))
      place(top + left, dx: X(x) - 10pt, dy: Y(k) - 21pt, text(size: 11pt, fill: COL.at(k), lab))
    }
    dot(1, calc.ln(2), $-2$)
    dot(2, calc.ln(3), $|3$)
    dot(0, calc.ln(6), $+6$)
  }),
  caption: [$log$ unrolls the three axes into three parallel lines, one per sign, with each number placed at $ln$ of its magnitude. To fuse $-2 fu |3$: *add the positions* ($ln 2 + ln 3 = ln 6$) and *add the line numbers* ($1 + 2 = 0$, back to the $+$ line). Answer: $+6$.],
)

#ok[*Exponents are pairs.* Since $log$ turns powers into multiplying, an exponent should multiply *both* parts of the log, and the two parts can be multiplied by *different* things:
$
a^((k, x)) := (k sg_a, m_a^x), quad k in ZZ_3, quad x in RR.
$
A whole number $n$ is the pair $(n mod 3, n)$, so this includes whole-number powers. The laws still hold, and *every value stays on an axis*. #lean("epow", "zpow_eq_epow", "epow_add", "epow_mul", "fu_epow")]

#figure(
  pair(
    doodle(size: 250, unit: 48, reach: 2, pts: (
      (armxy(1, 2), $(1, 1)$, COL.at(1)),
      (armxy(0, 2), $(0, 1)$, COL.at(0)),
      (armxy(2, 2), $(2, 1)$, COL.at(2)),
      (armxy(2, 0.5), $(2, -1)$, COL.at(2).darken(30%)),
      (armxy(2, calc.sqrt(2)), $(2, 1/2)$, COL.at(2).darken(50%)),
    )),
    text(size: 13pt, table(
      columns: 3, inset: 5pt, align: (center, left, center),
      table.header([*pair*], [*what it does*], [*to* $-2$]),
      [$(1, 1)$], [nothing], [$-2$],
      [$(0, 1)$], [keeps the magnitude, forgets the sign], [$+2$],
      [$(2, 1)$], [the mirror: swaps $-$ and $|$], [$|2$],
      [$(2, -1)$], [the inverse], [$|1/2$],
      [$(2, 1/2)$], [the square root], [$|sqrt(2)$],
      [$(2, 2)$], [squaring (the whole number $2$)], [$|4$],
    )),
  ),
  caption: [Some exponent pairs applied to $-2$. Each is a different operation, and all of them stay on the axes. #lean("epow_size", "mirror", "mirror_eq_epow", "inv_eq_epow", "sqrt_eq_epow")],
)

#aside[*So what about fractional powers?* With pairs they are fine and stay on the axes. "$1/2$" is the pair $(2, 1/2)$: multiplying it by $2 = (2, 2)$ gives $(4, 1) = (1, 1)$, which is $1$. That's the square root, and it is *unique*: $-2$ has exactly one square root, $|sqrt(2)$, because squaring never sends two signs to the same place (BravoReturns's "no repeated signs after squaring"). #lean("sqrt", "sqrt_sq", "sqrt_unique")

But "$1/3$" has *no* pair: $3 = (0, 3)$, and $(0, 3)$ times anything has first part $0$, never $1$. A whole number $n$ can be divided by exactly when $3$ doesn't divide it. #lean("exponent_unit_iff") That is the exponent-side view of "cubes are always positive": $-1$ and $|1$ have no cube roots on the axes. #lean("no_cube_root") And a single real number can't serve as an exponent off the $+$ axis at all. #lean("no_real_exponential") @eta is what happens when you insist on cube roots anyway.]

What about $a^(|1)$, a *pleccative* exponent? @walls shows it can't be a turned copy of $a$ on the axes; `planar.typ` shows where it goes.

= The two walls <walls>

#aside[This section is *proposals and explanations*, but every claim marked ✓ is proved. Category theory only asks one question: *which maps respect which operations?* Such a map is an *arrow*; an arrow with an arrow back is an *isomorphism* (the same thing in different clothes), and one from a structure to itself is a *symmetry*. A *group* is a structure whose operation has brackets that don't matter, an identity and inverses.]

== Fusion is a group, and log is an isomorphism

$(T^*, fu)$ is a group, and $log$ is an isomorphism from it to $(ZZ_3 times RR, +)$: pairs added part by part. #lean("lg_fu", "lg_inj", "lg_surj") So *the nonzero triaxial numbers under fusion are just "three signs times the real line"*, the three parallel lines of Section 5.

== The symmetries

Fusing by $a eq.not 0$ is a symmetry of combination (@fusion), and so is the mirror. Turning (three ways) and mirroring (two ways) move the three rays in all $6$ of their arrangements, and scaling stretches magnitudes: by Ellie's theorem these are *all* the symmetries of the tug of war.

#csquare($(b, c)$, $b cm c$, $(a fu b, a fu c)$, $a fu (b cm c)$, $cm$, $a fu$, $a fu$, $cm$)

== Combination has no shadow in any group

#theorem[No arrow from combination to a group][If $f$ sends triaxial numbers into any group and turns $cm$ into the group's operation, then $f$ sends every number to the identity.] #lean("cm_hom_trivial")
#proof[
  + $f(0) = f(0 cm 0) = f(0) f(0)$, so $f(0)$ is the identity (in a group you can cancel).
  + Take the three numbers $+m$, $-m$, $|m$. Each pair cancels to $0$ (picture below), so $f(+m) f(-m)$, $f(+m) f(|m)$ and $f(-m) f(|m)$ are all the identity.
  + The first two say $f(-m)$ and $f(|m)$ are both the inverse of $f(+m)$, so they're equal. Then the third says $f(-m)^2$ is the identity: *every value of $f$ squares to the identity.*
  + But every number is something combined with itself: $+m = +m/2 cm +m/2$. So $f(+m) = f(+m/2)^2$ = the identity. Same on every axis. #h(1fr) $square$
]

#figure(
  doodle(size: 200, unit: 30, reach: 2, pts: (
    (armxy(0, 2), $+m$, COL.at(0)), (armxy(1, 2), $-m$, COL.at(1)), (armxy(2, 2), $|m$, COL.at(2)),
  ), segs: ((armxy(0, 2), armxy(1, 2), (paint: black, dash: "dashed", thickness: 0.8pt)),
            (armxy(1, 2), armxy(2, 2), (paint: black, dash: "dashed", thickness: 0.8pt)),
            (armxy(2, 2), armxy(0, 2), (paint: black, dash: "dashed", thickness: 0.8pt)))),
  caption: [The cancelling triangle: every pair of the three cancels. No group can copy that, so any copy collapses.],
)

#aside[*Why this matters.* An exponential is supposed to be an arrow from an "adding" structure to a "multiplying" group. The theorem says: if the adding structure is combination, the arrow collapses. So *no exponential turns $cm$ into $fu$*, except the constant $+1$. #lean("no_exponential") Otoor's $exp$ and $ln$ were trying to be exactly such arrows, which is the deep reason they couldn't work. In category language: the "group completion" of $(T, cm)$ is the trivial group.

The moral: *exponents must come from a group*. The obvious candidate is $ZZ_3 times RR$, which is exactly where the exponent pairs live.]

== Exponents are the arrows from fusion to itself

A power map $a |-> a^e$ should be an arrow from $(T^*, fu)$ to itself: $(a fu b)^e = a^e fu b^e$. Through $log$, that's an arrow from $ZZ_3 times RR$ to itself, built from four pieces:

- signs to signs: multiply by some $k in ZZ_3$;
- magnitudes to magnitudes (continuous ones): multiply by some $x in RR$;
- signs to magnitudes: only $0$, because $3 v = 0$ forces $v = 0$;
- *magnitudes to signs: only $0$*, with no continuity needed: $x = 3 dot (x slash 3)$, and three times any sign is $+$. The same holds for $9$ signs, $27$, any finite number. #lean("no_size_to_sign")

So *the continuous power maps are exactly the pairs $(k, x)$* of @powers (the second piece is standard, not yet in Lean), and *every power map keeps positive numbers positive*. #lean("power_keeps_positive") The pairs form a number system $ZZ_3 times RR$, added and multiplied part by part; a whole number $n$ sits inside as $(n mod 3, n)$, and can be divided by exactly when $3 divides.not n$. #lean("exponent_unit_iff") Its first part is the field $FF_3$: *fusion adds signs, powers multiply them*, and $(a fu b)^n = a^n fu b^n$ is just $n(sg_a + sg_b) = n sg_a + n sg_b$.

#pair(
  labelled[fusion adds signs][#otable($fu$, (a, b) => a + b, cs: 30pt)],
  labelled[powers multiply them: sign of $a^n$][#table(
    columns: (30pt,) * 4, rows: (30pt,) * 4, align: center + horizon,
    [$n$], ..signs,
    ..range(3).map(n => ([$#n$],) + range(3).map(s => signcell(mod3(n * s)))).flatten(),
  )],
)

== Pleconators, in one line

The Discord asked for a *pleconator*: a $p$ with $p fu a = +1$ *and* $p fu (+1 fi a) = +1$. In a group, inverses are unique #lean("inverse_unique"), so $p = +1 fi a$, and then $(+1 fi a)^2 = +1$, so $a = +1$. #lean("pleconator") A second inverse can only exist if fusion stops being associative, which would also break every law of exponents.

#aside[*Past the walls.* Wall 2 says a magnitude can't become a sign while there are finitely many signs. Let the signs fill a whole circle and it can: that is where $pi$, Euler's formula and $2^(|1)$ live. They are in the planar document, `planar.typ`.]


// =================================================================

#part("II", [Further out], [More signs ($eta$, $mu$ and the Prüfer group), the famous constants, and Leon's tables.])

= $eta$ and $mu$: the triaxial imaginaries <eta>

BravoReturns started this on the Discord (05/12/2026):

#block(inset: (left: 14pt), stroke: (left: 1.5pt + luma(170)), text(size: 14pt)[
_Squares are invertible in pleccative because $++ = +$, $-- = |$, $|| = -$. There are no repeated signs after squaring, meaning no square root can have two different signs. Thus $a^2 = b^2$ means $a = b$. However, cube roots are not invertible because $+++ = +$, $--- = +$, $||| = +$. They all turn into positives, meaning a cube root could have been any sign. Thus $a^3 = b^3$ means $a = {+b, -b, |b}$. The only sign that maintains its original self when cubed is $+$, so $root(3, +1) = +1$. However, the other two aren't so lucky, becoming imaginary: $root(3, -1) = eta$, $root(3, |1) = mu$. This also means $eta^3 = -1$, $mu^3 = |1$, $eta^6 = (eta^3)^2 = (-1)^2 = |1$. Therefore $eta^6 = mu^3$._])

#ok[*Every step.* Squaring is a shuffle, cubing is a collapse. #lean("sqrt_unique", "cube_sign", "no_cube_root") And this is *exactly* how $i$ was invented: on the real line every square is positive, so $sqrt(-1)$ needed a new number. On the axes every cube is positive, so $root(3, -1)$ needs a new number. $eta$ is to the triaxial numbers what $i$ is to the uniaxial ones.]

#figure(
  grid(columns: 4, column-gutter: 0.6em, align: center + horizon,
    labelled[two signs][#rays(2, size: 140, len: 40, start: 0deg, col: k => (COL.at(0), COL.at(1)).at(k), lab: k => ($+1$, $-1$).at(k))],
    labelled[add $i = sqrt(-1)$: four][#rays(4, size: 140, len: 40, start: 0deg, col: k => (COL.at(0), luma(120), COL.at(1), luma(120)).at(k), lab: k => ($+1$, $i$, $-1$, $-i$).at(k))],
    labelled[three signs][#rays(3, size: 140, len: 40, col: k => COL.at(k), lab: k => ($+1$, $-1$, $|1$).at(k))],
    labelled[add $eta = root(3, -1)$: nine][#rays(9, size: 140, len: 40, col: k => ninecol(k), lab: k => ninename.at(k), thick: k => if calc.rem(k, 3) == 0 { 2pt } else { 0.9pt })],
  ),
  caption: [Left: adding a square root of $-1$ to the two uniaxial signs gives four directions. Right: adding a cube root of $-1$ to the three triaxial signs gives *nine*. The old axes are the thick ones.],
)

== The nine signs

$eta^3 = -1$, so three $eta$s make one $-$: *$eta$ has sign $1 slash 3$*, a third of the way from $+$ to $-$ (Otoor's notation). The old signs keep their names, and the new ones are the thirds in between:
#align(center, text(size: 13pt, table(columns: 10, inset: 5pt, align: center,
  [sign], ..([$0$], [$1/3$], [$2/3$], [$1$], [$4/3$], [$5/3$], [$2$], [$7/3$], [$8/3$]),
  [name], ..range(9).map(k => table.cell(fill: ninecol(k).lighten(80%))[#ninename.at(k)]),
)))
Signs still *add mod 3*, magnitudes multiply as before: $eta fu eta = (1/3 + 1/3, 1 times 1) = (2/3, 1) = mu$. (Multiplying every sign by $3$ gives whole numbers mod $9$ instead, which is how the Lean file counts them: same arithmetic, other units.) Here is every power of every sign, up to the ninth (*read across* for one sign's powers, *down* for one power of every sign; the old axes are the rows with a thick line above):

#{
  let ps = range(1, 10)
  align(center, text(size: 12.5pt, table(
    columns: (44pt,) * (ps.len()), rows: 25pt, align: center + horizon,
    stroke: (x, y) => (rest: 0.5pt + luma(120), top: if y > 0 and calc.rem(y - 1, 3) == 0 { 1.6pt } else { 0.5pt + luma(120) },
      right: if x == 2 or x == 5 { 1.6pt } else { 0.5pt + luma(120) }),
    ..ps.map(p => if p == 1 { [$x$] } else { [$x^#p$] }),
    ..range(9).map(k => ps.map(p => ninecell(p * k))).flatten(),
  )))
} #lean("Sign9", "toNine", "toNine_add", "eta", "mu")

#ok[Reading off the $eta$ row: $eta^2 = mu$, $eta^3 = -1$, $eta^4 = -eta$, $eta^6 = |1 = mu^3$. All as BravoReturns and luna said. #lean("eta_cube", "mu_cube", "mu_eq_eta_sq", "eta_four", "eta_five", "eta_six") (Here $-eta$ means $-1 fu eta$: $eta$ turned a further third of a turn.) And $eta^9 = +1$, with no smaller power doing it. #lean("eta_order")]

*Three things to read off the table* (each is "multiply the sign by $n$ mod $9$", so they can be checked by hand):
- *Columns $x^2, x^4, x^5, x^7, x^8$ are shuffles*: every sign appears exactly once. These are the powers $n$ that $3$ doesn't divide, and each can be undone, so every sign has exactly one square root, one fifth root, and so on. Follow squaring from $eta$: $eta -> mu -> -eta -> |mu -> |eta -> -mu -> eta$, all six new signs in one loop, while the old $-$ and $|$ swap and $+$ stays put.
- *Columns $x^3$ and $x^6$ collapse three to one*, onto the old axes: cube roots come in threes.
- *Count the $+1$s going down a column*: $x^n = +1$ has $1$, $3$ or $9$ solutions, the largest of these that divides $n$. Nine for $x^9$, three for $x^3$ and $x^6$ (the old axes: they are the cube roots of $+1$), one otherwise.

== Questions from the Discord, answered

#{
  set text(size: 13.5pt)
  table(columns: (auto, 1fr), inset: 6pt, align: (left, left),
    table.header([*asked on the Discord*], [*answer*]),
    [Is $eta^2 = |1$?], [No: $eta^2 = mu$, sign $2 slash 3$. It takes six: $eta^6$ has sign $6 slash 3 = 2$, which is $|1$.],
    [Is $mu^2 = eta$?], [No: $mu^2 = eta^4 = -eta$ (the $mu$ row, $x^2$ column). #lean("mu_sq")],
    [Is there a 4th root of unity in $eta$?], [No new ones: $x^4 = +1$ only for $x = +1$. $4$ shares no factor with $9$, so 4th powers just shuffle the signs. $i$ is a two-armed idea; here the natural roots are cube roots. #lean("fourth_roots_of_one")],
    [Is $eta$ the only cube root of $-1$?], [There are three, $eta$, $-eta$, $|eta$ (signs $1/3$, $4/3$, $7/3$); picking one is a convention, like $i$ against $-i$. So $eta^2 in {mu, -mu, |mu}$, as BravoReturns said. #lean("cube_roots_of_mOne")],
    [Do nine-signs cube back onto the axes?], [Always. #lean("cube_on_axes")],
    [Why a cube root, when $|^2$ is $-$ and $-^2$ is $+$?], [Careful: $-^2$ is $|$, not $+$. #lean("mOne_sq") Squares *shuffle* the signs; cubes *collapse* them:],
  )
}

#pair(
  labelled[squaring: a shuffle][#text(size: 14pt, table(columns: 3, align: center + horizon, inset: 6pt, stroke: none,
    ..range(3).map(k => (signcell(k), $arrow.r$, signcell(mod3(2 * k)))).flatten()))],
  labelled[cubing: a collapse][#text(size: 14pt, table(columns: 3, align: center + horizon, inset: 6pt, stroke: none,
    ..range(3).map(k => (signcell(k), $arrow.r$, signcell(mod3(3 * k)))).flatten()))],
)

== Where the tower ends: the Prüfer group

*Why keep going?* We added $eta$ because $-1$ had no cube root. Now $eta$ has none either: no nine-sign cubes to $eta$. #lean("eta_no_cube_root") So we add signs in *ninths of a turn* ($27$ signs), whose cube roots need $27$ths ($81$ signs), and so on. Each level contains the one before, and squares never cause trouble on the way. #lean("nine_sq_inj")

#figure(
  grid(columns: 4, column-gutter: 0.6em, align: center + horizon,
    labelled[$3$ signs][#rays(3, size: 120, len: 44, col: k => COL.at(k))],
    labelled[$9$ signs][#rays(9, size: 120, len: 44, col: k => ninecol(k), thick: k => if calc.rem(k, 3) == 0 { 2pt } else { 0.8pt })],
    labelled[$27$ signs][#rays(27, size: 120, len: 44, col: k => if calc.rem(k, 9) == 0 { COL.at(calc.quo(k, 9)) } else if calc.rem(k, 3) == 0 { luma(120) } else { luma(190) }, thick: k => if calc.rem(k, 9) == 0 { 2pt } else { 0.6pt })],
    labelled[$81$ signs][#rays(81, size: 120, len: 44, col: k => if calc.rem(k, 27) == 0 { COL.at(calc.quo(k, 27)) } else { luma(200) }, thick: k => if calc.rem(k, 27) == 0 { 2pt } else { 0.4pt })],
  ),
  caption: [The tower of signs. Every level keeps the one before it (darker) and puts two new arms between each pair.],
)

All the levels together have a name: the *Prüfer $3$-group*, written $ZZ(3^infinity)$ (after Heinz Prüfer, 1923). Its signs are the fractions of a turn with a power of $3$ on the bottom. Knowing its name tells us four things for free (these are standard facts, not in our Lean file):

+ *The tower is finished there.* Every sign in $ZZ(3^infinity)$ has a cube root, indeed an $n$-th root for every $n$, and it is the smallest system of signs containing $+, -, |$ with that property. Roots are not unique: a sign has exactly *three* cube roots, a third of a turn apart, just like the three cube roots of $-1$.
+ *Half a turn is never a sign.* $1 slash 2$ has no power of $3$ on the bottom, so the real line's $-1$ never appears, and neither does $i$ (a quarter turn): the tower is three-armed all the way up. It fills the circle densely, but full of gaps; it is *not* the circle.
+ *Exponents grow up too.* At $3$ signs an exponent multiplies the sign mod $3$; at $9$, mod $9$; at the top, by a *$3$-adic integer*: a number written in base $3$ with infinitely many digits going left, which knows its remainder mod $3$, mod $9$, mod $27$, … all at once. So the exponent pairs of @powers become ($3$-adic integer, real number).
+ *Wall 2 bends but holds.* Our proof that a magnitude can't become a sign used one fixed $N$: $x = N dot (x slash N)$, and $N$ times any sign is $+$. #lean("no_size_to_sign") In $ZZ(3^infinity)$ no single $N$ works, and indeed additive maps from magnitudes to signs *exist*, but only wild ones that need the axiom of choice. Every *continuous* one is still zero (the signs are countable, the magnitudes a continuum). So powers of positive numbers stay positive, and $pi$ still arrives only with the full circle (`planar.typ`).

#proposal[*Combination on nine arms.* Ellie's description, *twice the midpoint along the star*, works for any number of arms, and on two arms it is ordinary addition. On nine arms it is Otoor's rule unchanged: same arm, magnitudes add; different arms, the bigger wins by the difference. Fusion still distributes over it (turning keeps "same arm or not"), and every result of @combination to @fusion carries over, including "brackets matter exactly when three arms pull". Ellie's bracket rule ($|b| >= |a| + |c|$) holds unchanged on nine arms: checked on 100,000 random triples, and her proof never counts the arms. The price: $eta$ cancels $+1$, though they are only $40 degree$ apart. The alternative, $a + b eta + c eta^2$ as points *off* the arms, is planar (`planar.typ`).]

// =================================================================

= The famous constants on the axes: $phi$, Fibonacci and the plastic number <constants>

Leon asked on the Discord: _"Since $phi = (1 + sqrt(5)) slash 2$ and $psi = (1 - sqrt(5)) slash 2$, is the $n$-th Fibonacci number $(phi^n - psi^n) slash sqrt(5)$?"_ Yes: that is *Binet's formula*, and it is exact ($(phi^5 - psi^5) slash sqrt(5) = 5$). This section asks how much of it survives *on the axes*. In short: $phi$ survives, $psi$ splits in two, Binet survives in a new form, and the axes' own golden ratio is the *plastic number* (see the Rosetta table, page 1).

== The golden equation: $phi$ is there, $psi$ splits in two

The golden ratio is the positive solution of $x^2 = x + 1$. On the axes, read the square as fusion and the $+$ as combination:
$
x fu x = x cm +1.
$
$phi approx +#num(PHI)$ solves it: $phi^2 = phi + 1$ on the $+$ ray. Is there anything on the other rays? *No*, and the reason is a sign count. If $x$ has sign $sg$, then $x^2$ has sign $2 sg$, but $x cm +1$ has sign $sg$ or $+$. For $sg = -$, $2 sg = |$; for $sg = |$, $2 sg = -$: never a match. #lean("gold", "gold_sq", "gold_unique")

On the real line the same equation has *two* roots, $phi$ on the $+$ side and $psi = 1 - phi approx -#num(PHI - 1)$ on the $-$ side, one per ray. Where did $psi$ go? Ask the axes for $1 - phi$ directly. Separation gives two answers, because $phi$ is bigger than $1$:
$
+1 se phi = {-1 slash phi, quad |1 slash phi}, quad quad 1 slash phi = phi - 1 approx #num(PHI - 1).
$
#lean("psi_two") *$psi$ splits into the two opposites of $1 slash phi$.* Both keep the two famous relations between $phi$ and $psi$ (the roots add to $1$ and multiply to "minus $1$"):
$
phi cm psi = +1, quad quad phi fu psi = "an opposite of" +1 quad (-1 "or" |1).
$
#lean("gold_cm_psi", "gold_fu_psi") What they lose is the equation itself: neither $psi$ solves $x^2 = x cm +1$, so on the axes it has one root, not two (figure below). #lean("psi_not_golden")

== Fibonacci by combination

Fibonacci's rule is "add the last two". On the axes, *combine* the last two:
$
x_(n+2) = x_(n+1) cm x_n.
$
Start with $+1, +1$ and nothing ever pulls the other way: $+1, +1, +2, +3, +5, +8, dots$ The Fibonacci numbers live on every ray (start with $-1, -1$ for the $-$ ray). #lean("cfib", "cfib_one_one") And the powers of $phi$ obey the rule exactly, for the reason the real ones do: multiply $phi^2 = phi cm 1$ through by $phi^n$, which is allowed because *fusion distributes over combination* (@fusion). #lean("geom_of_root")

The new thing is what happens with *two different signs*. Then each step is a tug of war, and usually it ends: one side wins, and from then on the sequence grows like Fibonacci on the winner's ray. There is exactly one starting ratio where neither side ever wins:

#theorem[The balanced tug of war][Start with $+1$ and $psi = -1 slash phi$ (or $|1 slash phi$). Then the sequence never settles: it alternates between the two rays and shrinks by $1 slash phi$ each step,
$
+1, quad -0.618, quad +0.382, quad -0.236, quad +0.146, quad dots, quad x_n = (plus.minus) phi^(-n).
$
] #lean("cfib_balanced")

The reason is $1 - 1 slash phi = 1 slash phi^2$: each new term is the gap between the last two, and that gap is exactly the next power down. Start with any other ratio and the balance tips. Below $1 slash phi$ the $+$ side wins; above it, the other side wins (computed, not in Lean):

#figure(
  grid(columns: 3, column-gutter: 0.8em, align: center + bottom,
    labelled[seeds $+1, -0.55$: $+$ wins][#walk(cfibs((0, 1.0), (1, 0.55), 14), 1, luma(110), size: 175, unit: 62)],
    labelled[seeds $+1, -1 slash phi$: balanced][#walk(cfibs((0, 1.0), (1, PHI - 1), 14), 1, luma(110), size: 175, unit: 62)],
    labelled[seeds $+1, -0.7$: $-$ wins][#walk(cfibs((0, 1.0), (1, 0.7), 14), 1, luma(110), size: 175, unit: 62)],
  ),
  caption: [Fibonacci by combination, starting from two different signs. Each grey step joins a term to the next. Only the golden ratio keeps the tug of war going forever, zig-zagging into $0$.],
)

== Binet's formula on the axes

On the real line, $F_n = (phi^n - psi^n) slash sqrt(5)$. On the axes, take $psi_n$ to be the balanced sequence above ($+1, psi, +1 slash phi^2, dots$). Then:
$
phi^n se psi_n = sqrt(5) F_n quad "for every" n >= 1, "with either" psi.
$
#lean("binet_axes") When $n$ is even, $psi_n$ is on the $+$ ray and separation subtracts; when $n$ is odd, $psi_n$ is on the other ray and separation *adds* (@separation; different signs, magnitudes add). That is precisely the $-(-)$ in the real formula, done by the tug of war:

#{
  let F = fibs(12)
  let xs = cfibs((0, 1.0), (1, PHI - 1), 9)
  align(center, text(size: 13pt, table(
    columns: 6, align: center + horizon, inset: 6pt,
    table.header([$n$], [$phi^n$], [$psi_n$], [$phi^n se psi_n$], [$div sqrt(5)$], [$F_n$]),
    ..range(1, 9).map(n => {
      let (s, m) = xs.at(n)
      let r = if s == 0 { calc.pow(PHI, n) - m } else { calc.pow(PHI, n) + m }
      ([$#n$], [$+#num(calc.pow(PHI, n), d: 3)$], table.cell(fill: tint.at(s))[$#signs.at(s)#num(m, d: 3)$],
       [$+#num(r, d: 3)$], [$+#num(r / calc.sqrt(5), d: 3)$], [$#F.at(n)$])
    }).flatten(),
  )))
}

#ok[*Why $psi_n$ and not $psi^n$.* On the real line $psi_n$ _is_ the power $psi^n$: it alternates because $(-1)^2 = +1$. On the axes, powers of $-1 slash phi$ turn *a third of a turn* each time ($-1 fu -1 = |1$), visiting all three rays, so they are not the balanced sequence. The real line's two-step alternation has no fusion power behind it on the axes. This is the same clash as everywhere in this document: *Fibonacci is a two-armed story*. The axes' own version should be built from cubes, and it is.]

== Cubes instead of squares: the plastic number

On the real line, *squaring* forgets the sign, so the golden equation $x^2 = x + 1$ has one root on each of the two sides. On the axes it is *cubing* that forgets the sign (@eta). So the triaxial golden equation is
$
x^3 = x cm +1.
$
And it has *exactly one root on each ray*:
- on $+$: $rho^3 = rho + 1$, $rho approx #num(RHO)$, the *plastic number*;
- on $-$ and on $|$: the magnitude $kappa approx #num(KAP)$ with $kappa^3 = 1 - kappa$, giving $-kappa$ and $|kappa$.

#lean("cube_golden_iff", "plastic_exists_unique", "kappa_exists_unique") Compare the real line exactly: $phi^2 = phi + 1$ on the $+$ side, and $|psi|^2 = 1 - |psi|$ on the $-$ side. *The same pattern, with three arms instead of two.*

#figure(
  grid(columns: 3, column-gutter: 0.8em, align: center + bottom,
    labelled[real line: $x^2 = x + 1$][#box(width: 165pt, height: 150pt, {
      place(top + left, dy: 75pt, line(start: (5pt, 0pt), end: (160pt, 0pt), stroke: 1.4pt + luma(60)))
      for (x, lab, c) in ((PHI, $phi$, COL.at(0)), (-(PHI - 1), $psi$, COL.at(1)), (0, $0$, black)) {
        let px = 82 + x * 45
        place(top + left, dx: px * 1pt - 3.5pt, dy: 71.5pt, circle(radius: 3.5pt, fill: c))
        place(top + left, dx: px * 1pt - 8pt, dy: 81pt, text(size: 13pt, fill: c, lab))
      }
    })],
    labelled[axes: $x^2 = x cm 1$ and $1 se phi$][#doodle(size: 165, unit: 45, reach: 1, pts: (
      (armxy(0, PHI), $phi$, COL.at(0)), (armxy(1, PHI - 1), $psi$, COL.at(1).lighten(40%)), (armxy(2, PHI - 1), $psi$, COL.at(2).lighten(40%))))],
    labelled[axes: $x^3 = x cm 1$][#doodle(size: 165, unit: 50, reach: 1, pts: (
      (armxy(0, RHO), $rho$, COL.at(0)), (armxy(1, KAP), $-kappa$, COL.at(1)), (armxy(2, KAP), $|kappa$, COL.at(2))))],
  ),
  caption: [Left: the real golden equation has a root on each side. Middle: on the axes $x^2 = x cm 1$ has only $phi$; the two pale $psi$s are $1 se phi$, which don't solve it. Right: the cube equation has a root on every ray.],
)

The sequence that goes with $x^3 = x + 1$ is *Padovan's*: $x_(n+3) = x_(n+1) + x_n$, i.e. $1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16, 21, dots$, whose ratios tend to $rho$. On the axes, *each of the three roots gives a sequence of powers that obeys it*:
$
x_(n+3) = x_(n+1) cm x_n quad "for" x_n = rho^n, quad (-kappa)^n, quad (|kappa)^n.
$
#lean("geom_of_root") (Same proof as for $phi$: multiply $x^3 = x cm 1$ through by $x^n$.) The powers of $-kappa$ turn a third of a turn each step, visiting $-$, $|$, $+$ in turn, and shrink: *this* is the triaxial $psi^n$. Where the real $psi^n$ flips between two sides, the triaxial one turns through three.

#figure(
  grid(columns: 3, column-gutter: 0.8em, align: center + bottom,
    labelled[$rho^n$: grows on $+$][#walk(range(5).map(n => (0, calc.pow(RHO, n))), 1, COL.at(0), size: 175, unit: 40, reach: 2, maxr: 3.2)],
    labelled[$(-kappa)^n$: turns one way][#walk(range(12).map(n => (calc.rem(n, 3), calc.pow(KAP, n))), 1, luma(110), size: 175, unit: 62)],
    labelled[$(|kappa)^n$: turns the other][#walk(range(12).map(n => (calc.rem(2 * n, 3), calc.pow(KAP, n))), 1, luma(110), size: 175, unit: 62)],
  ),
  caption: [The three solutions of the triaxial Padovan rule $x_(n+3) = x_(n+1) cm x_n$ that are powers: one per ray. The two shrinking ones are spirals of thirds of a turn.],
)

== Any number of arms: one root per arm

The two golden equations are one pattern. On a hedgehog with $N$ arms, the equation
$
x^N = x cm +1
$
has *exactly one root on every arm*. On $+$ it is the magnitude $r > 1$ with $r^N = r + 1$; on every other arm it is the same magnitude $k < 1$ with $k^N = 1 - k$.

#proof[An $N$-th power of any sign is $+$ (the sign is multiplied by $N$). So $x cm +1$ must land on $+$. On the $+$ arm that reads $m^N = m + 1$: one solution, since $m^N - m$ climbs from below $1$ to infinity once $m > 1$. On any other arm, $x$ must lose the tug of war: $m < 1$ and $m^N = 1 - m$, one solution since the left side climbs and the right side falls.]

#{
  let bis(f, lo, hi) = { let (a, b) = (lo, hi); for i in range(60) { let c = (a + b) / 2; if f(a) * f(c) <= 0 { b = c } else { a = c } }; a }
  align(center, text(size: 13pt, table(columns: 4, inset: 6pt, align: center,
    table.header([*arms* $N$], [*root on* $+$], [*root on every other arm*], [*name*]),
    ..((2, [$phi$ and $psi$: the real line]), (3, [$rho$ and $kappa$: plastic]), (4, []), (9, [with $eta$])).map(((n, name)) => (
      [$#n$], [$#num(bis(m => calc.pow(m, n) - m - 1, 1, 2))$], [$#num(bis(m => calc.pow(m, n) + m - 1, 0, 1))$], name)).flatten(),
  )))
}

So the golden ratio and the plastic number are the first two of a family, one per hedgehog. A side effect: on nine arms the golden and plastic equations find *no* roots on the new $eta$ arms (the signs don't match); it takes $x^9$ to reach them.

#openq[*Is there a triaxial Binet formula for Padovan?* On the real line, the Padovan numbers are $a rho^n + b alpha^n + overline(b) overline(alpha)^n$, where $alpha, overline(alpha)$ are the other two roots of $x^3 = x + 1$; but those are *complex* (magnitude $approx 0.869$), off the axes. On the axes the other roots are $-kappa$ and $|kappa$ instead. Can the Padovan numbers be built from $rho^n$, $(-kappa)^n$ and $(|kappa)^n$ with $cm$ and $se$? (Combination isn't associative, so the order of combining would matter.)]


// =================================================================

= Leon's tables <tables>

Every operation on signs is a $3 times 3$ table (the *column* is $a$, the *row* is $b$), and tables can be added cell by cell, which is *fusing the results*. Write the signs as numbers $0, 1, 2$ and name the three basic tables:
$
F = a + b, quad quad D = a - b, quad quad E = a b,
$
the fusion table, the diffusion table, and the power table (the sign of $a^n$, with $n = b$).

== Table equations

Leon's sketch, made exact: the fusion table added to itself is $2F$, and $2F$ splits as $(F + D) + (F - D)$, a table that depends only on the column plus one that depends only on the row.

#teq((ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$=$], (ntab((a, b) => 2 * (a + b)), [$2F$: sign of $(a fu b)^2$]))
#v(0.4em)
#teq((ntab((a, b) => 2 * (a + b)), [$2F$]), [$=$], (ntab((a, b) => 2 * a), [$F + D = 2a$: columns]), [$+$], (ntab((a, b) => 2 * b), [$F - D = 2b$: rows]))

*$2F$ is the squaring table*, the sign of $(a fu b)^2 = a^2 fu b^2$; and $F + D$ is the sign of $(a fu b) fu (a fi b) = a^2$, $F - D$ the sign of $b^2$. Since squaring swaps $-$ and $|$, $2F$ is the fusion table in a mirror. #lean("table_add", "table_sub") (Leon's label "exponent table?" is almost right: it is the table of one exponent, $2$. The table of *all* exponents is $E$.) More of the same kind:

#teq((ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$=$], (ntab((a, b) => 0), [$3F = 0$: cubes are $+$]))
#v(0.4em)
#teq((ntab((a, b) => a - b), [$D$]), [$+$], (ntab((a, b) => b - a), [$D^T$ (turned over)]), [$=$], (ntab((a, b) => 0), [$0$]))
#v(0.4em)
#teq((ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a * b), [$E$]), [$+ 1 =$], (ntab((a, b) => (a + 1) * (b + 1)), [$E$, labels moved on by one]))

The last one is $(a + b) + a b + 1 = (a + 1)(b + 1)$. #lean("table_fu_pow", "table_transpose")

== Taking the tables further

*Multiples of the fusion table are power tables.* Adding $F$ to itself $n$ times gives $n F$, the sign table of $(a fu b)^n$. After three it repeats:

#align(center, grid(columns: 5, column-gutter: 1em,
  ..range(5).map(n => labelled[$#n F$: $(a fu b)^#n$][#grid3((a, b) => n * (a + b), cs: 24pt)]),
))

*Adding the power table to itself.* The power table $E$: row $sg_a$, column $n$ (mod 3), entry the sign of $a^n$, which is $n sg_a$. Adding a table to itself fuses each entry with itself, so $k$ copies give the sign of $(a^n)^k = a^(k n)$: #lean("table_pow_add")
- *twice* is squaring every entry: the two middle columns *swap* ($n = 1 <-> 2$), so the table becomes its own mirror;
- *three times* is cubing: *everything is $+$*;
- and the table is *symmetric*: the sign of $a^n$ is $n sg_a$, so the base's sign and the exponent's remainder play the same part.

#align(center, grid(columns: 3, column-gutter: 1.5em,
  ..range(1, 4).map(k => labelled[#if k == 1 [$E$: sign of $a^n$] else [$#k E$: sign of $a^(#k n)$]][#table(
    columns: (24pt,) * 4, rows: (24pt,) * 4, align: center + horizon, inset: 1pt,
    [], ..range(3).map(n => [$#n$]),
    ..range(3).map(sa => ([#signs.at(sa)],) + range(3).map(n => signcell(mod3(k * n * sa)))).flatten(),
  )]),
))

With the nine signs, the same game walks down the tower: the power table there has $81$ entries using all nine signs; *three copies land every entry back on the old axes* (cubes of nine-signs are old signs #lean("cube_on_axes")) and *nine copies make everything $+$*. Each tripling drops one level.

#align(center, grid(columns: 2, column-gutter: 1.5em,
  ..((1, [$E$: sign of $x^n$, nine signs]), (3, [$3E$: back on the axes])).map(((k, lab)) => labelled[#lab][#text(size: 9pt, table(
    columns: (19pt,) * 10, rows: 17pt, align: center + horizon, inset: 0pt,
    [], ..range(9).map(n => [$#n$]),
    ..range(9).map(sa => (ninename.at(sa),) + range(9).map(n => ninecell(k * n * sa))).flatten(),
  ))]),
))

*Three copies of the nine-sign fusion table is the old table, tiled.* Tripling sends every nine-sign to an old sign, and it only remembers $a + b$ mod 3, so the result is the $3 times 3$ fusion table repeated in a $3 times 3$ pattern. That is the tower $ZZ_3 -> ZZ_9$ read backwards, drawn:

#align(center, grid(columns: 2, column-gutter: 2em, align: bottom,
  labelled[$F$, nine signs][#text(size: 8pt, table(columns: (15pt,) * 9, rows: 15pt, inset: 0pt, align: center + horizon, stroke: 0.3pt + luma(200),
    ..range(9).map(b => range(9).map(a => table.cell(fill: ninecol(mod9(a + b)).lighten(55%))[])).flatten()))],
  labelled[$3 F$: the old table, tiled][#text(size: 8pt, table(columns: (15pt,) * 9, rows: 15pt, inset: 0pt, align: center + horizon, stroke: 0.3pt + luma(200),
    ..range(9).map(b => range(9).map(a => table.cell(fill: tint.at(mod3(a + b)))[#text(size: 8pt, signs.at(mod3(a + b)))])).flatten()))],
))

*Fibonacci on tables.* Since tables add, they can do Fibonacci: start with the diffusion table $T_0 = D$ and the fusion table $T_1 = F$, and let each table be the sum of the two before, $T_(n+2) = T_(n+1) + T_n$. The sequence comes back after *eight* steps, and halfway, at four, it is *the mirror image* of where it started:

#{
  let fm = (1, 0, 1, 1, 2, 0, 2, 2, 1, 0)   // Fibonacci mod 3 from F_(-1)
  align(center, grid(columns: 5, column-gutter: 0.9em, row-gutter: 0.6em,
    ..range(9).map(n => labelled[#text(size: 12pt)[$T_#n$#if n == 0 [ $= D$] else if n == 1 [ $= F$] else if n == 4 [: mirror of $T_0$] else if n == 8 [ $= T_0$]]][#grid3((a, b) => fm.at(n) * (a - b) + fm.at(n + 1) * (a + b), cs: 22pt)])))
}

Look who turns up: $T_2 = F + D$ and $T_7 = F - D$ are Leon's tables, the two halves of $2F$ above. The Fibonacci sequence of tables walks through both. This works for *any* two starting tables: four Fibonacci steps multiply everything by $2$, which swaps $-$ and $|$. #lean("tstep", "fib_tables_mirror") With nine signs it takes twelve steps to reach the mirror and twenty-four to come back. #lean("fib_tables_mirror_nine") (These are the Fibonacci numbers mod 3 and mod 9: $0, 1, 1, 2, 0, 2, 2, 1, 0, dots$, with $F_4 = 3$ and $F_5 = 5 equiv 2$. @constants does Fibonacci with magnitudes.)

*Pascal's triangle by fusion.* Put a number $a$ at the top, $+1$ outside, and let each cell be the fusion of the two above. Every cell is a power of the top: row $n$, place $k$ holds $a^binom(n, k)$. #lean("fpas", "fpas_eq_zpow") With $a = -2$ the magnitudes are $2^binom(n, k)$ and the signs are Pascal's triangle mod 3, a *three-coloured Sierpiński triangle*:

#figure(
  {
    let N = 27
    let w = 9
    let rows = ((1,),)
    for n in range(1, N) {
      let p = rows.at(-1)
      rows.push(range(n + 1).map(k => mod3((if k > 0 { p.at(k - 1) } else { 0 }) + (if k < p.len() { p.at(k) } else { 0 }))))
    }
    box(width: N * w * 1pt, height: N * w * 1pt, for n in range(N) { for k in range(n + 1) {
      place(top + left, dx: ((N - 1 - n) * w / 2 + k * w) * 1pt, dy: n * w * 1pt,
        box(width: w * 1pt, height: w * 1pt, fill: if rows.at(n).at(k) == 0 { tint.at(0) } else { COL.at(rows.at(n).at(k)) }))
    }})
  },
  caption: [Fusion's Pascal triangle from $-2$, 27 rows ($+$ pale, $-$ blue, $|$ green). The bottom third is three copies of the top third, and the *middle copy is the mirror image*: it is multiplied by $binom(2, 1) = 2$, which swaps $-$ and $|$. The same thing happens inside every copy, all the way down.],
)

*Where brackets matter, exactly.* Combine three unit numbers both ways round. Out of all $27$ choices of signs, the brackets matter in exactly $6$: *when all three arms pull at once*. #lean("unit_assoc_iff", "unit_same", "unit_diff", "two_one") With magnitudes too, the brackets can matter whenever three different signs meet.

#align(center, grid(columns: 3, column-gutter: 1.6em,
  ..range(3).map(u => labelled[third number $#signs.at(u) 1$][#table(
    columns: (24pt,) * 4, rows: (24pt,) * 4, align: center + horizon, inset: 1pt,
    [], ..range(3).map(sa => [$#signs.at(sa)$]),
    ..range(3).map(t => ([$#signs.at(t)$],) + range(3).map(sa => {
      let ok = tcm(tcm((sa, 1.0), (t, 1.0)), (u, 1.0)) == tcm((sa, 1.0), tcm((t, 1.0), (u, 1.0)))
      if ok { text(fill: rgb("#12A150"))[✓] } else { table.cell(fill: rgb("#FBE3D6"))[#text(fill: rgb("#D9822B"))[✗]] }
    })).flatten(),
  )]),
))

*Every table is a polynomial.* There are $3^9 = 19683$ sign tables in all, every one of them a *polynomial* in $a$ and $b$: for example, the "same sign?" table is $1 - (a - b)^2$. #lean("table_same_poly")

*Every sign once in every row and column* (a *Latin square*): whatever $a$ and $c$ are, $a fu x = c$ has exactly one solution. Combination of unit numbers is the opposite: mostly $0$, because each number has two opposites.

#pair(
  labelled[fusion: a Latin square][#grid3((a, b) => a + b)],
  labelled[combination of unit numbers][#table(
    columns: (40pt,) * 4, rows: (30pt,) * 4, align: center + horizon,
    $cm$, ..signs.map(s => [$#s 1$]),
    ..range(3).map(b => ([$#signs.at(b) 1$],) + range(3).map(a => if a == b { table.cell(fill: tint.at(a))[$#signs.at(a) 2$] } else { [$0$] })).flatten(),
  )],
)

*The nine-sign fusion table.* With $eta$, fusion adds signs in thirds. The old $3 times 3$ table sits inside, on every third row and column:

#{
  align(center, text(size: 11pt, table(
    columns: (30pt,) * 10, rows: 26pt, align: center + horizon, inset: 1pt,
    $fu$, ..range(9).map(a => ninename.at(a)),
    ..range(9).map(b => (ninename.at(b),) + range(9).map(a => ninecell(a + b))).flatten(),
  )))
}

== Many signs: the power table as a picture

Climb the tower of @eta and keep drawing Leon's power table: row $n$, column $a$, the entry is the sign of $a^n$, which is $n a$ out of $N$. Draw each sign as its *colour*, going round the rainbow as the turn goes round: red is $+$, green is $-$, blue is $|$, and the new signs fill in between. (The fusion table is less exciting: adding turns just gives diagonal rainbow stripes, the same at every $N$.)

#let tfig(name, w: 100%) = image("figures/tables/" + name, width: w, scaling: "pixelated")
#align(center, grid(columns: 5, column-gutter: 0.5em,
  ..((3, [$3$ signs]), (9, [$9$]), (27, [$27$]), (81, [$81$]), (243, [$243$ (zoom in)])).map(((n, lab)) =>
    labelled(lab, tfig("power-" + str(n) + ".png", w: 88pt)))))

The animation `figures/tables/power-tower.gif` shows every $N$ from $3$ to $81$, then every third one up to $243$, pausing on the levels of the tower. Here is what forms as $N$ grows (computed, not in Lean):
- *The edges are slow rainbows.* Row $0$ and column $0$ are all red ($a^0 = +1$). Rows $1, 2, 3$ go round the rainbow once, twice, three times.
- *Top and bottom are mirror images.* Row $N - n$ is row $n$ with every colour mirrored ($-$ and $|$ swapped), because $-n a$ is the mirror of $n a$. With $n a = a n$, which flips the picture across its diagonal, that gives the picture its four-fold symmetry.
- *The middle is a checkerboard, and it never settles.* Near $n = N slash 2$, each step along a row turns almost exactly *half a turn*, so neighbouring cells nearly flip to the opposite colour. But half a turn is never a sign at any level (@eta, the Prüfer group), so the flip is always slightly off: the error drifts slowly across the row, and that drift is the rings.
- *The rings are hyperbolas.* One colour sits where $n a$ is the same sign, the curves $n a = c + j N$: a whole family of hyperbolas, nested ever more tightly as $N$ grows.
- *The thirds collapse.* Rows and columns divisible by $3$ use only a third of the colours; at $81$ signs, rows $27$ and $54$ use only red, green and blue: three cubings land on the old axes. Every row that $3$ doesn't divide uses each colour exactly once.

*Adding the power table to itself makes copies.* $k$ copies of the table, $k E$, has entry $k n a$. Row $n$ of $k E$ is row $k n$ of $E$, and each row repeats $k$ times, so the picture shrinks into a $k times k$ grid of copies. Three copies are exact: $3 n a$ out of $81$ is $n a$ out of $27$, so *$3 E$ on $81$ signs is the $27$-sign table, tiled*: the tower read backwards, just like the fusion tables earlier.

#figure(tfig("tiling.png"), caption: [Three copies of the $81$-sign table are the $27$-sign table, tiled (`figures/tables/tiling.typ`).])

The other numbers of copies are near-copies, slightly sheared, because $81$ isn't divisible by $2$ or $4$:

#align(center, grid(columns: 4, column-gutter: 0.6em,
  labelled([$E$, $81$ signs], tfig("power-81.png", w: 100pt)),
  labelled([$2 E$], tfig("power-81-times-2.png", w: 100pt)),
  labelled([$3 E$: exact copies], tfig("power-81-times-3.png", w: 100pt)),
  labelled([$4 E$], tfig("power-81-times-4.png", w: 100pt)),
))

*Dividing scrambles.* Dividing the exponent is taking roots: for $n$ that $3$ doesn't divide, every sign has exactly one $n$-th root (@eta), with sign $n^(-1) a$, where $n^(-1)$ is the number with $n dot n^(-1) = 1$ out of $81$. So the root table is the power table with its rows *reordered*, row $n$ taking the place of row $n^(-1)$. Multiplying the exponent keeps neighbouring rows together (copies); inverting it sends neighbours far apart, and the rings dissolve into noise:

#align(center, grid(columns: 2, column-gutter: 1.2em,
  labelled([powers $a^n$, the $54$ rows $3 divides.not n$], tfig("powers-81-units.png", w: 170pt)),
  labelled([roots $a^(1 slash n)$, same rows], tfig("roots-81.png", w: 170pt)),
))

// =================================================================

#part("III", [Other magnitudes], [Halves and thirds: the dyadic rationals, the surreal numbers, and three-player Hackenbush.])

= Halves and thirds: the dyadic numbers and the surreals <surreal>

A triaxial number has two parts, a sign and a magnitude, and each can be changed without touching the other. Part II turned the first dial: three signs, then nine, then the whole Prüfer group. This part turns the second, and follows a hunch of Leon's: the *dyadic rationals* $k slash 2^n$ look a lot like our tower of signs $k slash 3^n$. Is that a path to the surreal numbers?

== Two different twos

The real line has a tower of signs too. Its two signs, $+1$ and $-1$, are half a turn apart; $i$ adds the quarter turns; $sqrt(i)$ the eighths; and so on. All of them together are the turns $k slash 2^n$: the *dyadic* turns, the Prüfer $2$-group. Ours are the turns $k slash 3^n$, the Prüfer $3$-group (@eta). So on the *sign* side the match is exact: *dyadic is to the line what triadic is to the tripod.* It is the "all the new signs" row of the Rosetta table.

But the dyadic rationals also turn up somewhere else: as *magnitudes*, in Conway's surreal numbers. The surreals are born on days. On day $0$ there is $0$; on day $1$, $+1$ and $-1$; on day $2$, $plus.minus 2$ and $plus.minus 1 slash 2$; on day $3$, $plus.minus 3$, $plus.minus 3 slash 2$, $plus.minus 3 slash 4$, $plus.minus 1 slash 4$. Each new number is the *simplest* one fitting between two older ones, and between two neighbours that is their midpoint. So *the numbers born on finite days are exactly the dyadic rationals*, and here the $2$ is *halving*.

These are two different twos. One counts the directions of the line; the other is the midpoint. On the real line they coincide, because Conway's construction has two sides, a left and a right, which are $+$ and $-$. On the tripod they come apart:

#align(center, text(size: 14pt, table(columns: 3, inset: 7pt, align: (left, left, left),
  table.header([], [*real line*], [*tripod*]),
  [signs are born by], [halving the turn: $plus.minus 1, plus.minus i, dots$], [*thirding* the turn: $+, -, |, eta, dots$],
  [magnitudes are born by], [halving: $1, 1 slash 2, 1 slash 4, dots$], [*halving*, still: $1, 1 slash 2, 1 slash 4, dots$],
)))

Halving is already at the heart of Part I: Ellie's combination is *twice the midpoint*. Along each ray the tripod is just the positive half of the line, so its magnitudes are born exactly as Conway's are. *Magnitudes halve; signs third.*

== Surreal magnitudes

Here is the observation that makes the surreals reachable without any new machinery. Go back through Part I and ask what the magnitudes were actually asked to do. Combination adds them, compares them, and subtracts the smaller from the bigger. Separation does the same. Fusion multiplies them, diffusion divides, and powers repeat. The bracket theorem, the bracket gap and Ellie's midpoint are inequalities between sums. *Nothing else.* So every definition and every algebraic law of Sections 1 to 5 works with magnitudes from any *ordered field*: anything with $+$, $-$, $times$, $div$ and $<$ behaving as usual.

The surreal numbers are an ordered field, and a very large one: they contain every real number, the infinite $omega$, the infinitesimal $epsilon = 1 slash omega$, $sqrt(omega)$, $omega - 1$, and every ordered field there is fits inside them. So the *surreal tripod* is simply: $0$, or a sign and a positive surreal magnitude.
$
+omega cm |1 = +(omega - 1), quad quad +omega cm |omega = 0, quad quad -epsilon fu |omega = +1, quad quad (-omega)^3 = +omega^3.
$
Brackets matter exactly as before: $(+omega cm |omega) cm -epsilon = -epsilon$ but $+omega cm (|omega cm -epsilon) = +epsilon$.

How far does it go? Further than one might expect. The surreals are *real-closed*: a polynomial that changes sign between two surreals has a root between them, just as for real numbers. That is all the root-counting of @constants used, so on the surreal tripod $x^N = x cm +1$ still has exactly one root per arm (the same $phi$, $rho$, $kappa$, and no new ones). The surreals even have their own $exp$ and $ln$ (Gonshor's), so the logarithm pairs $(sg, ln m)$ of @powers survive. What does *not* carry over automatically are the *forcing* theorems ("combination and fusion are the only ones"), which use that the real numbers have no gaps: over the surreals there are more order-preserving maps. Our Lean file fixes the magnitudes as real numbers, so all of this is checked on paper, not yet in Lean.

#proposal[*Two dials, one picture.* The sign dial and the magnitude dial can be set independently:
#align(center, text(size: 13pt, table(columns: 3, inset: 6pt, align: (left, left, left),
  table.header([*system*], [*signs*], [*magnitudes*]),
  [the real line], [$ZZ_2$: $+, -$], [real],
  [the triaxial numbers], [$ZZ_3$: $+, -, |$], [real],
  [with $eta$], [$ZZ_9$], [real],
  [the whole tower], [$ZZ(3^infinity)$, the Prüfer group], [real],
  [the surreal tripod], [$ZZ_3$], [surreal],
  [everything at once], [$ZZ(3^infinity)$], [surreal],
)))
Combination, as twice the midpoint along the star, and fusion, adding signs and multiplying magnitudes, make sense in every row.]

== The game route: three-player Hackenbush

Conway found the surreals by playing games. In two-player *Hackenbush* each player cuts edges of their own colour, and every position is worth a number: a stalk of $n$ red edges is $n$, blue ones are $-n$, and a red edge with a blue one on top is $1 slash 2$. Infinite stalks give $omega$, and so on. Our site has a *three*-player Hackenbush, and the obvious question is whether it gives *triaxial* surreals. The first experiments (`hackenbush/research/SURREALS.md`) say: partly.

- *The integers survive exactly.* A position of separate stalks, $a$ red, $b$ green and $c$ blue edges, behaves in every race exactly like the triple $chevron.l a, b, c chevron.r$, and adding one edge of each colour changes nothing. *Snapping that triple gives the flat sum*: the winner is the biggest total, by its lead over the middle one.
- *Halves need a third player to stay out of it.* A green edge holding up a red one is half a green, exactly as in Conway's game, but only while blue is absent. With three players the outcome of a sum is no longer decided by the outcomes of its parts: one player can decide which of the other two wins (the *kingmaker*).
- *What does survive is three pairwise values.* Freeze one colour and Conway's value of the other two is well defined; the three pairwise values add exactly under sums, and for separate stalks they add up to $0$. For stacked positions they don't, and the leftover, the *curl*, measures how much the colours are stacked.

So the game naturally lands in the *plane* of triples $chevron.l a, b, c chevron.r$ (`planar.typ`), and the tripod is what you see after snapping, which is the flat sum again.

#openq[*Is there a triaxial Conway construction?* Conway builds every number as ${L | R}$, the simplest number between a left set and a right set. Is there a three-sided version, ${A | B | C}$, whose numbers born on finite days are the tripod with dyadic magnitudes (or something stranger), and whose games are three-player Hackenbush? The kingmaker shows it cannot just copy Conway's rules: some coarser notion of "worth" is needed. A good first target: which triples of pairwise values are realised by finite three-colour trees?]

#part("IV", [Checking it], [What is proved in Lean, and how the proof was checked.])

= The Lean certificate <cert>

#let cert = json("lean/Triaxial.cert.json")

Every theorem cited with a ✓ Lean tag, here or in `planar.typ`, is proved in `lean/Triaxial.lean`, and every theorem in that file is cited in one of the two documents or used by one that is. The check was made by `python tools/triaxial_cert.py`:

#block(stroke: 1pt + rgb("#12A150"), inset: 12pt, radius: 4pt, width: 100%, text(size: 13pt)[
  *Certificate.* File `lean/Triaxial.lean` (SHA-256 #raw(cert.sha256.slice(0, 16))…), checked #cert.date with #cert.lean, Mathlib #raw(cert.mathlib.slice(0, 12)). \
  *#cert.theorems theorems and #cert.definitions definitions; #cert.errors errors, #cert.warnings warnings, #cert.sorry `sorry`.* \
  Axioms used: #cert.axioms_used.join(", ") #if cert.nonstandard_axioms.len() == 0 [(Lean's three standard axioms, nothing else)]. \
  #cert.results declarations are cited in the two documents; the other #cert.helpers are helpers used by their proofs.
])

#figure(
  image("lean/Triaxial-map.png", width: 100%),
  caption: [The map of the Lean file. Every declaration sits on the circle, grouped by section of this document. A curve joins each one to the earlier results its proof uses (coloured) or the definitions it uses (grey). Big dots are the workhorses: combination `cm`, fusion `fu`, and the separation cases. Drawn by `tools/triaxial_map.py`.],
)

Below, every declaration by section: *black* ones are cited in the documents, #text(fill: luma(130))[grey] ones are helpers used by their proofs. Each one's statement in words is in the map, `lean/Triaxial.md`.

#{
  set text(size: 10.5pt)
  let secs = ()
  for d in cert.decls { if d.section not in secs { secs.push(d.section) } }
  for s in secs {
    block(above: 0.8em, below: 0.3em, text(size: 11.5pt, weight: "bold", s))
    par(justify: false, cert.decls.filter(d => d.section == s).map(d =>
      if d.role == "result" { raw(d.name) } else { text(fill: luma(130), raw(d.name)) }).join(h(0.7em)))
  }
}
