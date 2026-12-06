// =====================================================================================================
//  The Arms, from the ground up: combination, separation, fusion, diffusion, exponentiation.
//
//  A working document from the Discord (https://discord.gg/6WYWe4fxw), written up with Claude.
//  Every definition and theorem is checked in Lean, case by case, in lean/OtoorsTypst.lean; the Lean
//  name is in a comment next to each claim, like this:   // Lean: identity_unique
//
//  Compile:  typst compile otoors.typ        (python tools/check.py also checks that it compiles)
//
//  Conventions:
//    * signs are numbered  + = 0,  − = 1,  | = 2  (the book numbers | = 1, − = 2: the mirror image;
//      nothing below depends on the choice).
//    * in every operation table the ROW is a and the COLUMN is b, and the entry is a ∘ b.
//    * the tables are computed from the arithmetic of Z_3 (see `optable` below), so they cannot have typos.
// =====================================================================================================

#let stopselect = "STOP SELECTING EVERYTHING!!!!"

#set text(size: 20pt)
#set page(height: auto)
#set par(first-line-indent: 2em, linebreaks: "optimized")
#set enum(indent: 2em)
#set heading(numbering: "1.")

// ---------------------------------------------------------------------------- symbols
#let arbo = $bowtie.filled$    // an arbitrary operation
#let arbi = $bowtie.stroked$   // ... and its inverse
#let cm = $plus.o$             // combination (the tug of war)
#let se = $minus.o$            // separation (undoes combination)
#let fu = $times.o$            // fusion (multiplication)
#let fi = $div.o$              // diffusion (undoes fusion)
#let sg = $sigma$              // the sign of a number: sg_a
#let ns = $not sigma$          // "not the sign of": ns_b is either sign other than sg_b
#let np = $accent(+, circle)$  // "not positive"
#let nm = $accent(-, circle)$  // "not negative"
#let nl = $accent(|, circle)$  // "not pleccative"
#let iden(x) = $epsilon_#x$    // the identity of an operation
#let iff = $arrow.double.l.r$
#let if1 = "if"

// ---------------------------------------------------------------------------- helpers
// The three signs, indexed by their number in Z_3, and a light tint for each (+ red, − blue, | green).
#let signs = ($+$, $-$, $|$)
#let tint = (red.lighten(82%), blue.lighten(82%), green.lighten(82%))
#let mod3(x) = calc.rem-euclid(x, 3)
#let signcell(k) = table.cell(fill: tint.at(k))[#signs.at(k)]
#let numcell(k) = table.cell(fill: tint.at(k))[$#k$]
// An operation table: corner symbol, then f(i, j) for row i and column j, reduced mod 3.
#let optable(corner, f, cell: signcell, head: k => signs.at(k)) = table(
  columns: (34pt,) * 4, rows: (34pt,) * 4, align: center + horizon,
  corner, ..range(3).map(head),
  ..range(3).map(i => (head(i),) + range(3).map(j => cell(mod3(f(i, j))))).flatten(),
)
// The same without headers (for the patterns at the end).
#let grid3(f, cell: signcell) = table(
  columns: (34pt,) * 3, rows: (34pt,) * 3, align: center + horizon,
  ..range(3).map(i => range(3).map(j => cell(mod3(f(i, j))))).flatten(),
)
// A grey aside: the argument in plain words.
#let aside(body) = block(fill: luma(242), inset: 12pt, radius: 3pt, width: 100%, text(size: 15pt, body))
#let theorem(name, body) = block(stroke: (left: 2pt + luma(150)), inset: (left: 10pt, y: 4pt))[*#name.* #body]

#align(center)[
  #text(size: 30pt)[*The Arms, from the ground up*] \
  #text(size: 15pt)[A working document from the Pleccative Discord. Checked in Lean: `lean/OtoorsTypst.lean`.]
]

= Numbers

A number $a$ is either $0$, or a pair $(sg_a, m_a)$ of a *sign* $sg_a in {+, -, |}$ and a *magnitude* $m_a > 0$. We number the signs by $ZZ_3$, the integers modulo 3:
$
+ = 0, quad - = 1, quad | = 2.
$

The number $0$ has no sign. We write it $(emptyset, 0)$, and agree that anything with magnitude $0$ is $0$:
$
a = b iff lr(([sg_a = sg_b] and [m_a = m_b]), size: #150%) or (m_a = m_b = 0).
$
So $+0$, $-0$ and $|0$ are all the same number, $0$.

#aside[Why give $0$ no sign? Because it sits where the three rays meet, so it belongs to none of them more than the others. The equality rule makes this precise, and it saves work later: whenever a formula happens to produce magnitude $0$, the answer is automatically $0$, whatever sign the formula wrote down.]

= Operations, identities and inverses

Let $arbo$ be any binary operation. An *identity* for $arbo$ is a number $iden(arbo)$ that changes nothing:
$
a arbo iden(arbo) = iden(arbo) arbo a = a quad "for every" a.
$
If only $a arbo iden(arbo) = a$ holds, it is a *right identity*.

#theorem[An operation has at most one identity][ // Lean: identity_unique
  If $iden(arbo)_1$ and $iden(arbo)_2$ are both identities, then
  $
  iden(arbo)_1 = iden(arbo)_1 arbo iden(arbo)_2 = iden(arbo)_2.
  $
]

#aside[Read the middle expression twice. Because $iden(arbo)_2$ is an identity, putting it on the right changes nothing, so the middle equals $iden(arbo)_1$. Because $iden(arbo)_1$ is an identity, putting it on the left changes nothing, so the middle also equals $iden(arbo)_2$. One expression, two values, so they are equal. Notice the argument uses both sides: a mere right identity need not be unique.]

An *inverse operation* $arbi$ undoes $arbo$: $c arbi b$ is the set of every $x$ with $b arbo x = c$. So
$
b arbo x = c iff x in c arbi b.
$

#aside[We say "set" on purpose. For fusion the set always has exactly one element, and we can write $=$ instead of $in$. For combination it sometimes has *two*, and pretending otherwise is exactly what goes wrong when you try to define a single "negative".]

= Combination

Combination is the tug of war: same sign, the magnitudes add; different signs, the bigger magnitude wins by the difference. // Lean: cm
$
a cm b := cases(
  (sg_a, m_a + m_b) & if1 sg_a = sg_b,
  (sg_a, m_a - m_b) & if1 sg_a eq.not sg_b "and" m_a gt.eq m_b,
  (sg_b, m_b - m_a) & if1 sg_a eq.not sg_b "and" m_a < m_b,
)
$

#aside[No special case is needed for $0$. Its sign $emptyset$ differs from every sign, so $0 cm b$ lands in the last line and gives $b$, and $a cm 0$ lands in the middle line and gives $a$. And when two different signs have equal magnitudes, the middle line gives magnitude $0$, which is $0$: they cancel.]

#theorem[Identity][$0$ is the identity of combination, and the only one. In fact one example is enough: if $a cm e = a$ for a single $a eq.not 0$, then $e = 0$.] // Lean: zero_isIdentity, cm_eq_self

#aside[Suppose $a cm e = a$ with $e eq.not 0$. If $e$ has $a$'s sign, the magnitudes add and $a$ grows. If not, either $a$ shrinks (when $a$ is bigger) or the answer has $e$'s sign (when $e$ is bigger), or the two cancel to $0$. In no case do we get $a$ back.]

#theorem[Order and brackets][Combination is commutative. Brackets do not matter when all three numbers share a sign, but they do in general:
$
(+1 cm |1) cm -1 &= 0 cm -1 = -1, +1 cm (|1 cm -1) &= +1 cm 0 = +1.
$] // Lean: cm_comm, cm_assoc_same_sign, cm_not_assoc

#aside[The cause is that $+1$ cancels *both* $|1$ and $-1$. Whichever pair you combine first cancels, and the third number is left standing. On the ordinary number line every number has one opposite, and that is what lets brackets be moved freely.]

= Separation

Separation undoes combination: $a se b$ is every $x$ with $b cm x = a$. Write $ns_b$ for "either sign other than $sg_b$", so that $(ns_b, m)$ stands for *two* numbers. Then // Lean: se
$
a se b := cases(
  a & if1 b = 0,
  (ns_b, m_b) & if1 a = 0 "and" b eq.not 0,
  (sg_a, m_a + m_b) & if1 sg_a eq.not sg_b,
  (sg_a, m_a - m_b) & if1 sg_a = sg_b "and" m_a gt.eq m_b,
  (ns_b, m_b - m_a) & if1 sg_a = sg_b "and" m_a < m_b,
)
$
// Lean: se_zero_right, se_zero_left, se_diff, se_same_gt, se_self, se_same_lt

#aside[Each line answers "what must I combine with $b$ to get $a$?"

- *Different signs:* you need more of $a$'s sign, enough to beat $b$ and leave $m_a$ over: $m_a + m_b$. For example $+3 se -2 = +5$, since $-2 cm +5 = +3$.
- *Same sign, $a$ at least as big:* top up by the difference. $|5 se |2 = |3$.
- *Same sign, $a$ smaller:* you must pull $b$ back, and *either* other sign does it. $|1 se |2 = (nl, 1)$, that is $+1$ or $-1$. This is where two answers come from.
- *$a = 0$:* cancel $b$ completely, again with either other sign: $0 se b = (ns_b, m_b)$, the two *opposites* of $b$.

The first two lines must come first: $0$ has no sign, so it cannot go through the sign comparisons.]

#theorem[One or two answers][$a se b$ always has at least one element and at most two.] // Lean: se_nonempty, se_ncard_le_two

The notation extends: $np$, $nm$ and $nl$ mean "not positive", "not negative" and "not pleccative". Separation has a right identity, $0$ ($a se 0 = a$), but no left identity.

#aside[Why no single "negative"? Suppose we chose one opposite for every number, say $-x$, with $x cm (-x) = 0$. Then $-(-x)$ should be $x$ again. But the opposites of $+1$ are $|1$ and $-1$; if we pick $|1$, the opposites of $|1$ are $+1$ and $-1$, and so on around the three rays. Pairing three rays off two by two is impossible, so some number's opposite's opposite is not itself (in the book: `Arms.no_involutive_negation`).]

= Fusion

Fusion multiplies: the signs add in $ZZ_3$ and the magnitudes multiply. // Lean: tr
$
a fu b := cases(
  0 & if1 a = 0 "or" b = 0,
  (sg_a + sg_b, m_a times m_b) & "otherwise",
)
$

The identity of fusion is $+1$. Fusion is commutative and associative. // Lean: pOne_isIdentity, tr_comm, tr_assoc

#aside[Adding signs makes sense because the signs *are* $ZZ_3$: think of $+$ as no turn, $-$ as a third of a turn and $|$ as two thirds. Fusing adds the turns. The $0$ line is needed because $emptyset$ has no turn to add.]

The sign of $a fu b$, and the same table in $ZZ_3$ (row $a$, column $b$):

#align(center, grid(columns: 2, column-gutter: 2em,
  optable($fu$, (i, j) => i + j),
  optable($+$, (i, j) => i + j, cell: numcell, head: k => $#k$),
))

= Diffusion

Diffusion undoes fusion: signs subtract, magnitudes divide. For $b eq.not 0$, // Lean: fi
$
a fi b := cases(
  0 & if1 a = 0,
  (sg_a - sg_b, m_a div m_b) & "otherwise",
)
$

#theorem[Exactly one answer][$(a fu b) fi b = a$. Every $a eq.not 0$ has exactly one inverse, $+1 fi a = (-sg_a, 1 / m_a)$, with $a fu (+1 fi a) = +1$.] // Lean: fi_tr, fi_pOne, tr_inv, inv_unique

#aside[Here, unlike separation, nothing is lost: to undo a turn there is exactly one turn back, and to undo a scaling exactly one scaling back. So diffusion is an honest single-valued operation. It has a right identity, $+1$, but no left identity: $+1 fi a$ is the inverse of $a$, not $a$.]

The sign of $a fi b$ (row $a$, column $b$), and the same table in $ZZ_3$:

#align(center, grid(columns: 2, column-gutter: 2em,
  optable($fi$, (i, j) => i - j),
  optable($-$, (i, j) => i - j, cell: numcell, head: k => $#k$),
))

= Exponentiation

For a whole number $n$ (positive, zero or negative) and $a eq.not 0$, define // Lean: zpow
$
a^n := (n sg_a, m_a^n)
$
where $n sg_a$ is multiplication in $ZZ_3$. Equivalently, a power is repeated fusion, and a negative power is a diffusion:
$
a^0 = +1, quad a^(n+1) = a^n fu a, quad a^(-n) = +1 fi a^n.
$ // Lean: zpow_zero, zpow_succ, zpow_neg

#theorem[Laws of exponents][
  $
  a^(p+q) = a^p fu a^q, quad a^(p q) = (a^p)^q, quad (a fu b)^n = a^n fu b^n.
  $
] // Lean: zpow_add, zpow_mul, tr_zpow

#aside[All three laws are true for the same reason: a number is a turn and a size, and the two parts never interact. On sizes these are the familiar rules for powers of positive numbers. On turns, "add the turn $n$ times" is multiplication by $n$ in $ZZ_3$, and $(p + q) sg = p sg + q sg$, $(p q) sg = q (p sg)$ and $n(sg_a + sg_b) = n sg_a + n sg_b$ are just arithmetic mod 3.]

The sign of $a^n$ depends only on the remainder of $n$ on division by 3. So for any whole number $k$:

#align(center)[
  #table(
    columns: (70pt,) * 5, rows: (46pt,) * 4, align: center + horizon,
    [], [$a^0$], [$a^(3k+1)$], [$a^(3k+2)$], [$a^(3k)$],
    ..range(3).map(s => ([$#signs.at(s) m$], table.cell(fill: tint.at(0))[$+1$]) +
      (1, 2, 0).map(r => table.cell(fill: tint.at(mod3(r * s)))[$#signs.at(mod3(r * s)) m^n$])).flatten(),
  )
] // Lean: zpow_sign_three_mul

#aside[Two facts about $ZZ_3$ explain the whole table. First, $3 = 0$: three equal turns make a whole turn, so *every cube is positive*. Second, $2 = -1$: doubling a turn is the same as reversing it, so *a square has the sign of the inverse*. The $-$ and $|$ rows are mirror images of each other in the $3k+1$ and $3k+2$ columns for this reason.] // Lean: zpow_two_sign

== Which exponents work?

A fractional exponent $p / q$ asks us to divide the sign by $q$ in $ZZ_3$. That is possible exactly when 3 does not divide $q$.

- *Square roots always exist, and are unique.* In $ZZ_3$, $1/2 = 2$ (because $2 times 2 = 4 = 1$), so
  $
  sqrt(a) = (2 sg_a, sqrt(m_a)).
  $
  For example $sqrt(-1) = |1$ and $sqrt(|4) = -2$. // Lean: sqrt_sq, sqrt_unique
- *Cube roots exist only on the $+$ ray.* Every cube is positive, so $-8$ and $|8$ have no cube root, while $+8$ has three: $+2$, $-2$ and $|2$. // Lean: cube_sign, no_cube_root
- *Real exponents work only on the $+$ ray:* $(+, m)^x = (+, m^x)$. // Lean: rpow_add, no_real_exponential
- *Pleccative exponents ($2^(|1)$) do not exist.* No rule turns $cm$ into $fu$ (the book's `Arms.no_exponential`).

#aside[Why can't $-2$ have a real power $(-2)^x$ for every $x$? If it did, with the law $a^(x+y) = a^x fu a^y$, then $-2 = (-2)^1 = ((-2)^(1/3))^3$ would be a cube, and every cube is positive. The same trick rules out any base off the $+$ ray. For square roots there is no such obstruction, because halving is possible in $ZZ_3$: the only square root of $+1$ is $+1$ itself, which is why the Arms have no "minus one" that squares to $+1$.]

#pagebreak()

= Patterns in the tables

#text(size: 15pt)[_Originally quarantined as "too scary for the general public". They turn out to be friendly: every pattern below is arithmetic mod 3._]

Call the row $i$ and the column $j$, so the fusion table is $F = i + j$ and the diffusion table is $D = i - j$. Adding and subtracting them cell by cell:

#align(center)[
  #grid(columns: 2, column-gutter: 3em, row-gutter: 0.5em, align: center,
    grid3((i, j) => 2 * i), grid3((i, j) => 2 * j),
    [$F + D = 2 i$], [$F - D = 2 j$],
  )
]

#aside[$F + D = (i + j) + (i - j) = 2 i$ depends only on the row, and $F - D = 2 j$ only on the column. And $2 i$ is the sign of $a^2$: doubling a sign is squaring the number. Since $2 = -1$ in $ZZ_3$, it is also the sign of the inverse, which is why each line reads $+, |, -$: $+$ stays put, and $-$ and $|$ swap.]

Adding and subtracting those two:

#align(center)[
  #grid(columns: 2, column-gutter: 3em, row-gutter: 0.5em, align: center,
    grid3((i, j) => 2 * (i + j)), grid3((i, j) => 2 * (i - j)),
    [$2 i + 2 j = 2 F$], [$2 i - 2 j = 2 D$],
  )
]

And adding the fusion table to itself gives the same thing as the first:
$
F + F = (F + D) + (F - D) = 2 F.
$

#aside[*Is "$fu + fu$" the exponent table?* Yes: $2 F$ is the sign table of $(a fu b)^2$, and adding $F$ to itself $n$ times gives the sign table of $(a fu b)^n$. That is the law $(a fu b)^n = a^n fu b^n$ seen on signs alone. Likewise $2 D$ is the sign table of $(a fi b)^2$.

Three consequences worth knowing:
+ $3 F = 0$: the cube table is all $+$.
+ $2 F = -F$: the square table is the fusion table with $-$ and $|$ swapped.
+ $4 F = F$: the tables repeat every three powers, so $a^4$ has the sign of $a$.]
