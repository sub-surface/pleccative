// =====================================================================================================
//  Otoor's notes on the Arms: combination, separation, fusion, diffusion, exponentiation.
//
//  A working document from the Discord (https://discord.gg/6WYWe4fxw). Every definition here is
//  checked in Lean, case by case, in lean/OtoorsTypst.lean; the Lean name is given in a comment
//  next to each claim, like this:  // Lean: identity_unique
//
//  Compile:  typst compile otoors.typ        (python tools/check.py also checks it compiles)
//
//  Notation used in this file (it differs from the book in two harmless ways):
//    * signs are numbered  + = 0,  − = 1,  | = 2.  The book numbers | = 1, − = 2. The two numberings
//      are mirror images; every table below comes out the same shape either way.
//    * fusion ⊗ is the book's ×, diffusion ⊘ is the book's ÷, combination ⊕ is the book's ◎,
//      separation ⊖ is the book's anticombination.
// =====================================================================================================

#let stopselect = "STOP SELECTING EVERYTHING!!!!"

#set text(size: 20pt)
#set page(height: auto)
#set par(first-line-indent: 2em, linebreaks: "optimized")
#set enum(indent: 2em)

// ---------------------------------------------------------------------------- symbols
#let arbo = $bowtie.filled$    // an arbitrary operation
#let arbi = $bowtie.stroked$   // ... and its inverse
#let fu = $times.o$            // fusion (multiplication)
#let cm = $plus.o$             // combination (the tug of war)
#let se = $minus.o$            // separation (undoing combination)
#let fi = $div.o$              // diffusion (undoing fusion)
#let ambs = $tilde$
#let sg = $sigma$              // the sign of a number: sg_a
#let iden(x) = $epsilon_#x$    // the identity of an operation
#let if1 = "if"
#let pm = $plus.minus$
#let pl = $plus.double$
#let ml = $tack.l.short$
#let np = $accent(+, circle)$  // "not positive"
#let nm = $accent(-, circle)$  // "not negative"
#let nl = $accent(|, circle)$  // "not pleccative"
#let ns = $not sigma$          // "not the sign of": ns_b is either sign other than sg_b
#let ns1 = scale(x: -100%)[$sigma.alt$]
#let iff = $arrow.double.l.r$

// ---------------------------------------------------------------------------- helpers
// A 3x3 table of signs or residues, and a 4x4 operation table with a header row and column.
#let grid3(..cells) = table(columns: (30pt,) * 3, rows: (30pt,) * 3, align: horizon, ..cells)
#let optable(..cells) = table(columns: (30pt,) * 4, rows: (30pt,) * 4, align: horizon, ..cells)
// A grey aside: explanations added while checking the notes (not part of the definitions).
#let aside(body) = block(fill: luma(240), inset: 10pt, radius: 3pt, width: 100%,
  text(size: 15pt)[#body])

= Numbers

Any number $a$ consists of a sign $sg_a$ isomorphic to $ZZ_3$ (the integers modulo 3) where $+ "is" 0, - "is" 1, "and" | "is" 2$, and a magnitude $m_a$ such that $m in RR^(+)$ (zero included).

$
a = b iff lr(([sg_a = sg_b] and [m_a = m_b]), size: #150%) or (m_a = m_b = 0)
$

Note that $0$ is a signless number; any instance of $+0,-0, "or" |0$ is equivalent to $0$, the ordered pair $(emptyset,0)$.

#aside[Because of the equality rule above, any pair with magnitude $0$ _is_ $0$, whatever sign it carries. Several definitions below rely on this: they never need a separate case for $0$, except where the sign $emptyset$ would have to be added or compared.]

= Identities and inverses

The identity element of an arbitrary binary operation $a arbo b$ is defined as the number $iden(arbo)$ such that:

$
a arbo iden(arbo) = a
$

An operation $arbo$ has an inverse $arbi$ such that:
$
a arbi a = iden(arbo)\
a arbo (iden(arbo) arbi a) = iden(arbo)\
a arbo b = c iff a in c arbi b
$

#aside[The last line says $a in c arbi b$ rather than $a = c arbi b$: separation (below) can have *two* answers, so $c arbi b$ is in general a set. For diffusion it always has exactly one.]

An operation's identity is unique, proven like so: // Lean: identity_unique

$
a arbo iden(arbo)_1 = iden(arbo)_1 arbo a & = a\
a arbo iden(arbo)_2 = iden(arbo)_2 arbo a & = a\
iden(arbo)_2 arbo iden(arbo)_1 = iden(arbo)_1 arbo iden(arbo)_2 & = iden(arbo)_2\
iden(arbo)_1 arbo iden(arbo)_2 = iden(arbo)_2 arbo iden(arbo)_1 & = iden(arbo)_1\
iden(arbo)_1 & = iden(arbo)_2
$

#aside[The short version: $iden(arbo)_1 = iden(arbo)_1 arbo iden(arbo)_2 = iden(arbo)_2$. The first step uses that $iden(arbo)_2$ is an identity, the second that $iden(arbo)_1$ is. This needs a two-sided identity; for a one-sided one (like the right identities of separation and diffusion) uniqueness can fail.]

= Combination and separation

We define binary combination, written $a cm b$, like so: // Lean: cm
$
a cm b := cases(
  (sg_a,m_a+m_b) & if1 sg_a = sg_b\, "otherwise",
  (sg_a,m_a-m_b) & if1 m_a gt.eq m_b,
  (sg_b,m_b-m_a) & if1 m_a < m_b,
)
$

#aside[This handles $0$ by itself: $sg_0 = emptyset$ differs from every sign, so $0 cm b$ falls to the last line and gives $b$, and $a cm 0$ falls to the middle line and gives $a$. When $m_a = m_b$ on different rays the middle line gives magnitude $0$, which is $0$. Combination is commutative (Lean: `cm_comm`), and brackets do not matter when all three numbers share a sign (`cm_assoc_same_sign`), but they do in general: $(+1 cm |1) cm -1 = -1$ while $+1 cm (|1 cm -1) = +1$ (`cm_not_assoc`).]

The identity element of binary combination $iden(cm)$ is equal to $0$. // Lean: zero_isIdentity, cm_eq_self

#aside[In fact one example is enough: if $a cm e = a$ for a single $a eq.not 0$, then $e = 0$ (Lean: `cm_eq_self`).]

Combination has an inverse, named separation, written $a se b$: every $x$ with $b cm x = a$. It is defined like so: // Lean: se

$
a se b := cases(
  a & if1 b = 0,
  (ns_b, m_b) & if1 a = 0,
  (sg_a,m_a+m_b) & if1 sg_a eq.not sg_b\, "otherwise",
  (sg_a,m_a-m_b) & if1 m_a gt.eq m_b,
  (ns_b,m_b-m_a) & if1  m_a < m_b,
)
$

#aside[*Added: the first two lines.* Without them, $0 se b$ would fall into the "different signs" line (because $sg_0 = emptyset eq.not sg_b$) and give $(emptyset, m_b)$, which is not a number. The right answer is the two opposites of $b$: $0 se b = (ns_b, m_b) = {b fu |1, b fu -1}$ (Lean: `se_zero_left`).

Each line is checked in Lean: `se_zero_right`, `se_zero_left`, `se_diff`, `se_same_gt`, `se_self`, `se_same_lt`. Together: separation always has an answer and never more than two (`se_nonempty`, `se_ncard_le_two`).]

Separation has a right identity, $0$, but no left identity.

This is the first instance of using the notation $ns_x$, which means "not the sign of $x$". The symbols $np$, $nm$, and $nl$ can be used to mean "not positive", "not negative", and "not pleccative" respectively.

#aside[So $(ns_b, m)$ stands for *two* numbers, one on each of the other two rays. For example $|1 se |2 = (nl, 1) = {+1, -1}$. Try it in the playground: `|1 ⊖ |2`.]

= Fusion and diffusion

We define fusion, written $a fu b$, like so: // Lean: tr
$
a fu b := cases(
  0 & if1 a = 0 "or" b = 0,
  (sg_a + sg_b, m_a times m_b) & "otherwise",
)
$

The identity element of fusion $iden(fu)$ is equal to $+1$. // Lean: pOne_isIdentity

Adding $sg_a + sg_b$ is possible because the signs ${+,-,|}$ are isomorphic to $ZZ_3 = {0,1,2}$ as discussed earlier.

#aside[*Added: the $0$ line.* $sg_0 = emptyset$ cannot be added to a sign, so $0$ needs its own case. Fusion is commutative and associative (`tr_comm`, `tr_assoc`).]

Fusion has an inverse, diffusion, written $a fi b$, defined for $b eq.not 0$ like so: // Lean: fi
$
a fi b := cases(
  0 & if1 a = 0,
  (sg_a - sg_b,m_a div m_b) & "otherwise",
)
$

Diffusion has a right identity, $+1$, but no left identity.

#aside[Diffusion undoes fusion: $(a fu b) fi b = a$ (Lean: `fi_tr`). Unlike separation it always has exactly one answer: every number other than $0$ has exactly one inverse, $+1 fi a = (-sg_a, 1 / m_a)$ (`tr_inv`, `inv_unique`).]

We get two tables, one for the sign of the resulting number after fusing $a fu b$ and one for the sign of the resulting number after diffusing $a fi b$.

#aside[How to read them: in the fusion table it doesn't matter (fusion is commutative). In the diffusion table as written, the *column* is $a$ and the *row* is $b$: the entry is $sg_"column" - sg_"row"$. This matters for the patterns at the end.]

$
#optable(
  [$fu$],[$+$],[$-$],[$|$],
  [$+$] ,[$+$],[$-$],[$|$],
  [$-$] ,[$-$],[$|$],[$+$],
  [$|$] ,[$|$],[$+$],[$-$],
)
#optable(
  [$fi$],[$+$],[$-$],[$|$],
  [$+$] ,[$+$],[$-$],[$|$],
  [$-$] ,[$|$],[$+$],[$-$],
  [$|$] ,[$-$],[$|$],[$+$],
)
$

These tables are identical to addition and subtraction modulo 3 respectively, like so:

$
#optable(
  [$+$],[$0$],[$1$],[$2$],
  [$0$],[$0$],[$1$],[$2$],
  [$1$],[$1$],[$2$],[$0$],
  [$2$],[$2$],[$0$],[$1$],
)
#optable(
  [$-$],[$0$],[$1$],[$2$],
  [$0$],[$0$],[$1$],[$2$],
  [$1$],[$2$],[$0$],[$1$],
  [$2$],[$1$],[$2$],[$0$],
)
$

= Exponentiation

Now that combination, separation, fusion, and diffusion are well-defined, we can define exponentiation. For a whole number $n$ (positive, zero or negative) and $a eq.not 0$: // Lean: zpow

$
a^n := (n sg_a, m_a^n)
$

where $n sg_a$ is multiplication in $ZZ_3$ (add the sign to itself $n$ times). Equivalently, exponentiation is repeated fusion, and a negative power is a diffusion:

$
a^0 = +1, quad a^(n+1) = a^n fu a, quad a^(-n) = +1 fi a^n
$

// Lean: zpow_zero, zpow_succ, zpow_neg
It obeys the usual laws of exponents: // Lean: zpow_add, zpow_mul, tr_zpow

$
a^(p+q) = a^p fu a^q, quad a^(p q) = (a^p)^q, quad (a fu b)^n = a^n fu b^n
$

Here is a table showcasing the results of exponentiation. The sign depends only on what $n$ leaves after division by 3, so $k$ can be any whole number (negative ones included): // Lean: zpow_sign_three_mul

$
#table(
  columns: (80pt,80pt,80pt,80pt,80pt),
  rows: (50pt, 50pt, 50pt, 50pt),
  align: horizon,
  [    ],[$a^0$],[$a^(3k+1)$],[$a^(3k+2)$],[$a^(3k)$],
  [$+m$],[$+1$],[$+m^n$],[$+m^n$],[$+m^n$],
  [$-m$],[$+1$],[$-m^n$],[$|m^n$],[$+m^n$],
  [$|m$],[$+1$],[$|m^n$],[$-m^n$],[$+m^n$],
)
$

#aside[*Every cube lands on $+$*, because $3 sg = 0$ in $ZZ_3$. And *every square has the sign of the inverse*, because $2 = -1$ in $ZZ_3$: so $a^2$ and $+1 fi a$ always share a sign, the mirror of $a$'s (Lean: `zpow_two_sign`).]

== Which exponents work?

A fractional exponent $p/q$ needs the sign to be divided by $q$ in $ZZ_3$. That is possible exactly when $3$ does not divide $q$.

- *Square roots ($1/2$) always work, and are unique.* In $ZZ_3$, $1/2 = 2$ (since $2 times 2 = 4 = 1$), so
  $
  sqrt(a) = (2 sg_a, sqrt(m_a)).
  $
  For example $sqrt(-1) = |1$ and $sqrt(|4) = -2$. Every number has *exactly one* square root. // Lean: sqrt_sq, sqrt_unique
- *Cube roots ($1/3$) only work on $+$.* Every cube lands on $+$, so $|8$ and $-8$ have no cube root at all, and $+8$ has three: $+2$, $-2$ and $|2$. // Lean: cube_sign, no_cube_root
- *Real exponents only work on $+$.* $(+, m)^x = (+, m^x)$ for every real $x$. For a base off the $+$ ray it is impossible: $a = (a^(1/3))^3$ would be a cube, so its sign would be $+$. // Lean: rpow_add, no_real_exponential
- *Pleccative exponents ($2^(|1)$) do not exist at all.* No rule can turn $cm$ into $fu$ (the book's `Arms.no_exponential`). The Plane has an answer, and it leaves the grid.

#pagebreak()

NOTE: this stuff should be quarantined. This is too scary for the general public. BE WARNED.

This is observed when adding the values of each corresponding cell of the fusion and diffusion tables:

$
#grid3(
[$0$],[$2$],[$1$],
[$0$],[$2$],[$1$],
[$0$],[$2$],[$1$],
)
#grid3(
[$+$],[$|$],[$-$],
[$+$],[$|$],[$-$],
[$+$],[$|$],[$-$],
)
$

And similarly when subtracting the values of the fusion table from the diffusion table:

$
#grid3(
[$0$],[$0$],[$0$],
[$2$],[$2$],[$2$],
[$1$],[$1$],[$1$],
)
#grid3(
[$+$],[$+$],[$+$],
[$|$],[$|$],[$|$],
[$-$],[$-$],[$-$],
)
$

What does this mean? I have no fucking clue. But it's AWESOME.

#aside[*What it means.* Call the row $i$ and the column $j$. The fusion table is $F = i + j$ and the diffusion table (column minus row) is $D = j - i$. So
$
F + D = 2 j quad "(depends only on the column)", quad quad F - D = 2 i quad "(depends only on the row)".
$
And $2 j$ is exactly the sign of $b^2$ when $b$ has sign $j$: doubling a sign is squaring a number. Since $2 = -1$ in $ZZ_3$, it is also the sign of the inverse $+1 fi b$, which is why these rows read $0, 2, 1$: $+$ stays, $-$ and $|$ swap.]

Let's try to add and subtract these two tables:

$
#grid3(
[$0$],[$2$],[$1$],
[$2$],[$1$],[$0$],
[$1$],[$0$],[$2$],
)
#grid3(
[$+$],[$|$],[$-$],
[$|$],[$-$],[$+$],
[$-$],[$+$],[$|$],
)
#grid3(
[$0$],[$2$],[$1$],
[$1$],[$0$],[$2$],
[$2$],[$1$],[$0$],
)
#grid3(
[$+$],[$|$],[$-$],
[$-$],[$+$],[$|$],
[$|$],[$-$],[$+$],
)
$

#aside[The sum is $2 j + 2 i = 2(i + j) = 2 F$: the sign of $(a fu b)^2$. The difference is $2 j - 2 i = 2 D$: the sign of $(a fi b)^2$, with $a$ the column again.]

NOTE: this stuff should be quarantined. This is too scary for the general public. BE WARNED.

#pagebreak()

When we add the multiplication table to itself, is this the same as taking an exponent?

$
#optable(
  [$+$],[$0$],[$1$],[$2$],
  [$0$],[$0$],[$1$],[$2$],
  [$1$],[$1$],[$2$],[$0$],
  [$2$],[$2$],[$0$],[$1$],
)
+
#optable(
  [$+$],[$0$],[$1$],[$2$],
  [$0$],[$0$],[$1$],[$2$],
  [$1$],[$1$],[$2$],[$0$],
  [$2$],[$2$],[$0$],[$1$],
)
=
#grid3(
[$0$],[$2$],[$1$],
[$2$],[$1$],[$0$],
[$1$],[$0$],[$2$],
)
$

Recall the $fu$ + $fi$ table and $fu$ - $fi$ tables, respectively:

$
#grid3(
[$0$],[$2$],[$1$],
[$0$],[$2$],[$1$],
[$0$],[$2$],[$1$],
)

#grid3(
[$0$],[$0$],[$0$],
[$2$],[$2$],[$2$],
[$1$],[$1$],[$1$],
)
$

Summing them gives the same result

$
#grid3(
[$0$],[$2$],[$1$],
[$2$],[$1$],[$0$],
[$1$],[$0$],[$2$],
)
$

So,
\
$fu$ + $fi$ + $fu$ - $fi$ = $fu$ + $fu$ = Exponent table?

#aside[*Yes!* $F + F = 2 F$ is the sign table of $(a fu b)^2$, and in general $n F$ (the fusion table added to itself $n$ times, mod 3) is the sign table of $(a fu b)^n$. That is the law $(a fu b)^n = a^n fu b^n$ (Lean: `tr_zpow`) read off on the signs: the sign of $a^n$ is $n sg_a$, and $n sg_a + n sg_b = n (sg_a + sg_b)$.

*What can be done with this?* The whole sign side is arithmetic in $ZZ_3$, so every pattern of this kind is an identity like $n(i + j) = n i + n j$. Three that are worth knowing:
+ $3 F = 0$: every cube is $+$, so the cube table is all $+$.
+ $2 = -1$: squaring a sign mirrors it, so the square table is the fusion table with $-$ and $|$ swapped.
+ $4 = 1$: so $a^4$ has the same sign as $a$, and the tables repeat every three powers.]
