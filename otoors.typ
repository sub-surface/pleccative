// =====================================================================================================
//  The Arms, from the ground up
//  combination, separation, fusion, diffusion, logarithms, powers, roots, pleconators, and 2^|1.
//
//  A working document from the Pleccative Discord (https://discord.gg/6WYWe4fxw), written up with Claude.
//  Every definition and theorem about the Arms is checked in Lean, in lean/OtoorsTypst.lean; the Lean
//  name is in a comment next to each claim, like this:   // Lean: identity_unique
//  Every number printed in this file (tables, decimals, pictures) is computed by Typst itself from the
//  definitions, so it cannot drift from them.
//
//  Compile:  typst compile otoors.typ        (python tools/check.py also checks that it compiles)
//
//  Conventions:
//    * signs are numbered  + = 0,  − = 1,  | = 2  (the book numbers | = 1, − = 2: the mirror image;
//      nothing below depends on the choice).
//    * in every operation table the ROW is a and the COLUMN is b, and the entry is a ∘ b.
//    * colours: + red, − blue, | green (as on the site and in the book).
// =====================================================================================================

#let stopselect = "STOP SELECTING EVERYTHING!!!!"

#set text(size: 17pt)
#set page(height: auto, margin: 1.6cm)
#set par(first-line-indent: 1.5em, linebreaks: "optimized", justify: false)
#set enum(indent: 1.5em)
#set list(indent: 1.5em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => { if it.numbering != none { pagebreak(weak: true) }; v(0.4em); it; v(0.2em) }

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

// ---------------------------------------------------------------------------- signs, colours, tables
#let signs = ($+$, $-$, $|$)                                       // index = the sign's number in Z_3
#let COL = (rgb("#E5262D"), rgb("#1F5FFF"), rgb("#12A150"))        // +, −, |
#let tint = COL.map(c => c.lighten(82%))
#let mod3(x) = calc.rem-euclid(x, 3)
#let signcell(k) = table.cell(fill: tint.at(k))[#signs.at(k)]
#let numcell(k) = table.cell(fill: tint.at(k))[$#k$]
// An operation table: corner symbol, then f(i, j) for row i and column j, reduced mod 3.
#let optable(corner, f, cell: signcell, head: k => signs.at(k), cs: 34pt) = table(
  columns: (cs,) * 4, rows: (cs,) * 4, align: center + horizon,
  corner, ..range(3).map(head),
  ..range(3).map(i => (head(i),) + range(3).map(j => cell(mod3(f(i, j))))).flatten(),
)
// The same without headers (for the patterns).
#let grid3(f, cell: signcell, cs: 30pt) = table(
  columns: (cs,) * 3, rows: (cs,) * 3, align: center + horizon,
  ..range(3).map(i => range(3).map(j => cell(mod3(f(i, j))))).flatten(),
)
// A small labelled grid, for rows of examples.
#let labelled(lab, body) = align(center, stack(spacing: 6pt, body, text(size: 13pt, lab)))

// ---------------------------------------------------------------------------- blocks
#let aside(body) = block(fill: luma(243), inset: 12pt, radius: 3pt, width: 100%, text(size: 14pt, body))
#let theorem(name, body) = block(stroke: (left: 2.5pt + luma(140)), inset: (left: 12pt, y: 5pt), width: 100%)[*#name.* #body]
#let proof(body) = block(inset: (left: 12pt), text(size: 15pt)[_Proof, step by step._ #body])
#let example(body) = block(stroke: 0.6pt + luma(190), inset: 10pt, radius: 3pt, width: 100%)[#text(fill: luma(90))[*Example.*] #body]
#let num(x, d: 4) = str(calc.round(x, digits: d))

// ---------------------------------------------------------------------------- pictures
// Rays: + at 30°, − at 150°, | at 270° (each sign a third of a turn further round).
#let ANG = (30deg, 150deg, 270deg)
#let armxy(k, r) = (r * calc.cos(ANG.at(k)), r * calc.sin(ANG.at(k)))
#let addxy(p, q) = (p.at(0) + q.at(0), p.at(1) + q.at(1))
// The three rays, with dots at whole sizes; `pts` are (xy, label, colour); `segs` are (xy, xy, stroke).
#let doodle(size: 220, unit: 22, reach: 4, pts: (), segs: (), rings: ()) = {
  let c = size / 2
  let P(p) = ((c + p.at(0) * unit) * 1pt, (c - p.at(1) * unit) * 1pt)
  box(width: size * 1pt, height: size * 1pt, {
    for r in rings {
      let q = P((0, 0))
      place(top + left, dx: q.at(0) - r * unit * 1pt, dy: q.at(1) - r * unit * 1pt,
        circle(radius: r * unit * 1pt, stroke: (paint: luma(160), dash: "dashed", thickness: 0.6pt)))
    }
    for k in range(3) {
      place(top + left, line(start: P((0, 0)), end: P(armxy(k, reach + 0.4)), stroke: 1.6pt + COL.at(k)))
      for t in range(1, reach + 1) {
        let q = P(armxy(k, t))
        place(top + left, dx: q.at(0) - 1.6pt, dy: q.at(1) - 1.6pt, circle(radius: 1.6pt, fill: COL.at(k)))
      }
      let q = P(armxy(k, reach + 0.4 + 14 / unit))
      place(top + left, dx: q.at(0) - 5pt, dy: q.at(1) - 10pt, text(fill: COL.at(k), size: 16pt, signs.at(k)))
    }
    for sg in segs { place(top + left, line(start: P(sg.at(0)), end: P(sg.at(1)), stroke: sg.at(2))) }
    for pt in pts {
      let q = P(pt.at(0))
      place(top + left, dx: q.at(0) - 3.5pt, dy: q.at(1) - 3.5pt, circle(radius: 3.5pt, fill: pt.at(2)))
      place(top + left, dx: q.at(0) + 6pt, dy: q.at(1) - 7pt, text(size: 12pt, fill: pt.at(2), pt.at(1)))
    }
  })
}
// A plot of several functions on [x0, x1] × [y0, y1]; fs are (function, colour).
#let plot(fs, x0, x1, y0, y1, w: 440, h: 230) = box(width: w * 1pt, height: h * 1pt, stroke: 0.5pt + luma(190), {
  let X(x) = (x - x0) / (x1 - x0) * w * 1pt
  let Y(y) = (y1 - y) / (y1 - y0) * h * 1pt
  place(top + left, line(start: (X(x0), Y(0)), end: (X(x1), Y(0)), stroke: 0.5pt + luma(150)))
  place(top + left, line(start: (X(0), Y(y0)), end: (X(0), Y(y1)), stroke: 0.5pt + luma(150)))
  for t in range(calc.ceil(x0), calc.floor(x1) + 1) {
    place(top + left, dx: X(t) - 3pt, dy: Y(0) + 3pt, text(size: 10pt, fill: luma(110), str(t)))
  }
  for (f, col) in fs {
    let n = 160
    let pts = range(n + 1).map(i => { let x = x0 + (x1 - x0) * i / n; (X(x), Y(calc.clamp(f(x), y0, y1))) })
    place(top + left, curve(stroke: 1.5pt + col, curve.move(pts.at(0)), ..pts.slice(1).map(p => curve.line(p))))
  }
})

// ---------------------------------------------------------------------------- the three-way exponential
// e^{xP} = F0(x) + F1(x) P + F2(x) P²  (P = the cyclic shift, P³ = 1). Closed forms from the series.
#let Fk(k, x) = (calc.exp(x) + 2 * calc.exp(-x / 2) * calc.cos(calc.sqrt(3) * x / 2 - 2 * calc.pi * k / 3)) / 3
#let L2 = calc.ln(2)

// =====================================================================================================
#align(center)[
  #text(size: 30pt)[*The Arms, from the ground up*] \
  #v(2pt)
  #text(size: 14pt)[A working document from the Pleccative Discord · checked in Lean (`lean/OtoorsTypst.lean`)]
]

#v(0.6em)
#outline(depth: 1, title: [Contents])

#heading(level: 2, numbering: none, outlined: false)[How to read this]

- *White text* is the mathematics: definitions, theorems, worked examples.
- #box(fill: luma(243), inset: 3pt)[Grey boxes] explain the argument in plain words. You can skip them, but they are where the "why" lives.
- *Proofs are step by step.* Each step says which rule it uses.
- Every Arms theorem is checked by computer in Lean; the name is in the source as a `// Lean:` comment.

#figure(
  text(size: 13pt, table(
    columns: (auto, auto, 1fr, auto, auto, auto), align: (left, center, left, center, center, center), inset: 6pt,
    table.header([*operation*], [*symbol*], [*rule*], [*identity*], [*undone by*], [*answers*]),
    [combination], [$a cm b$], [same sign: add sizes; different: bigger wins by the difference], [$0$], [separation $se$], [1 or 2],
    [fusion], [$a fu b$], [add signs (mod 3), multiply sizes], [$+1$], [diffusion $fi$], [exactly 1],
    [power], [$a^n$], [multiply the sign by $n$, raise the size to $n$], [—], [roots], [0, 1 or 3],
    [logarithm], [$log a$], [$(sg_a, ln m_a)$: fusion becomes adding], [—], [—], [exactly 1],
  )),
  caption: [The whole document on one card.],
)

// =====================================================================================================
= Numbers

A number $a$ is either $0$, or a pair $(sg_a, m_a)$ of a *sign* $sg_a in {+, -, |}$ and a *magnitude* (size) $m_a > 0$. We number the signs by $ZZ_3$, the integers modulo 3:
$
+ = 0, quad - = 1, quad | = 2.
$

The number $0$ has no sign. We write it $(emptyset, 0)$, and agree that anything with magnitude $0$ is $0$:
$
a = b iff lr(([sg_a = sg_b] and [m_a = m_b]), size: #150%) or (m_a = m_b = 0).
$
So $+0$, $-0$ and $|0$ are all the same number, $0$.

#figure(
  doodle(size: 240, unit: 24, pts: (
    (armxy(0, 3), $+3$, COL.at(0)), (armxy(1, 2), $-2$, COL.at(1)), (armxy(2, 4), $|4$, COL.at(2)), ((0, 0), $0$, black),
  )),
  caption: [Three rays meeting at $0$. Each sign is a third of a turn further round than the last: $+$, then $-$, then $|$.],
)

#aside[*Why give $0$ no sign?* It sits where the three rays meet, so it belongs to none of them more than the others. The equality rule makes this precise, and it saves work later: whenever a formula produces magnitude $0$, the answer is automatically $0$, whatever sign the formula wrote down.

*Why number the signs mod 3?* Because the signs behave like turns. Going round by a third of a turn three times brings you back to where you started, just as $1 + 1 + 1 = 0$ in $ZZ_3$.]

// =====================================================================================================
= Identities and inverses

Let $arbo$ be any operation that takes two numbers and gives a number. An *identity* for $arbo$ is a number $iden(arbo)$ that changes nothing:
$
a arbo iden(arbo) = iden(arbo) arbo a = a quad "for every" a.
$
If only $a arbo iden(arbo) = a$ holds, it is a *right identity*.

#theorem[An operation has at most one identity][If $iden(arbo)_1$ and $iden(arbo)_2$ are both identities, then $iden(arbo)_1 = iden(arbo)_2$.] // Lean: identity_unique
#proof[
  + Look at the single expression $iden(arbo)_1 arbo iden(arbo)_2$.
  + $iden(arbo)_2$ is an identity, so putting it on the right changes nothing: the expression equals $iden(arbo)_1$.
  + $iden(arbo)_1$ is an identity, so putting it on the left changes nothing: the expression equals $iden(arbo)_2$.
  + One expression cannot have two values, so $iden(arbo)_1 = iden(arbo)_2$. #h(1fr) $square$
]

#aside[Notice that step 2 uses one side and step 3 uses the other. For an identity that only works on one side (a "right identity", like the ones separation and diffusion have) the argument breaks, and indeed there can be several.]

An *inverse operation* $arbi$ undoes $arbo$: $c arbi b$ is the set of every $x$ with $b arbo x = c$:
$
b arbo x = c iff x in c arbi b.
$
An *inverse of $a$* is any $x$ with $a arbo x = iden(arbo)$.

#theorem[If brackets don't matter, inverses are unique][If $arbo$ is associative ($(a arbo b) arbo c = a arbo (b arbo c)$) and has identity $iden(arbo)$, then a number has at most one inverse.]
#proof[
  Suppose $x$ and $y$ are both inverses of $a$, so $x arbo a = iden(arbo)$ and $a arbo y = iden(arbo)$ (for commutative operations these are the same condition).
  + $x = x arbo iden(arbo)$, because $iden(arbo)$ is the identity.
  + $= x arbo (a arbo y)$, because $a arbo y = iden(arbo)$.
  + $= (x arbo a) arbo y$, *because brackets don't matter*.
  + $= iden(arbo) arbo y$, because $x arbo a = iden(arbo)$.
  + $= y$. #h(1fr) $square$
]

#aside[This little proof runs the whole document. *Fusion* is associative, so every number has exactly one multiplicative inverse, and diffusion is an honest single-valued operation. *Combination* is not associative, and every number has *two* opposites: step 3 is exactly where it fails. And when the Discord asked for a second multiplicative inverse (the *pleconator*, @pleconators), this is the proof that says it can't exist unless fusion stops being associative.

That's also why we say "the *set* of every $x$" above: for separation the set sometimes has two elements.]

// =====================================================================================================
= Combination

Combination is a tug of war: same sign, the magnitudes add; different signs, the bigger magnitude wins by the difference. // Lean: cm
$
a cm b := cases(
  (sg_a, m_a + m_b) & if1 sg_a = sg_b,
  (sg_a, m_a - m_b) & if1 sg_a eq.not sg_b "and" m_a gt.eq m_b,
  (sg_b, m_b - m_a) & if1 sg_a eq.not sg_b "and" m_a < m_b,
)
$

#example[
  $+5 cm +2 = +7$ (same sign: add). #h(1em) $+5 cm |7 = |2$ (different: $|$ wins by 2). #h(1em) $-3 cm |3 = 0$ (a draw cancels).
]

#aside[No special case is needed for $0$. Its sign $emptyset$ differs from every sign, so $0 cm b$ lands in the last line and gives $b$, and $a cm 0$ lands in the middle line and gives $a$. When two different signs have equal magnitudes, the middle line gives magnitude $0$, which is $0$.]

#theorem[Identity][$0$ is the identity of combination. In fact one example is enough: if $a cm e = a$ for a single $a eq.not 0$, then $e = 0$.] // Lean: zero_isIdentity, cm_eq_self
#proof[
  Suppose $a cm e = a$ but $e eq.not 0$. There are only three possibilities:
  + $e$ has $a$'s sign. Then the sizes add, and $a$ gets bigger, not equal.
  + $e$ has a different sign and is smaller. Then $a$ loses some size, so it changes.
  + $e$ has a different sign and is at least as big. Then the answer has $e$'s sign, or is $0$; either way it isn't $a$.
  None of them gives back $a$, so $e = 0$. #h(1fr) $square$
]

#theorem[Order and brackets][Combination is commutative. Brackets don't matter when all three numbers share a sign, but they do in general:
$
(+1 cm |1) cm -1 &= 0 cm -1 = -1, \
+1 cm (|1 cm -1) &= +1 cm 0 = +1.
$] // Lean: cm_comm, cm_assoc_same_sign, cm_not_assoc

#aside[The cause is that $+1$ cancels *both* $|1$ and $-1$: whichever pair you combine first cancels, and the third number is left standing. On the ordinary number line each number has *one* opposite, and that's what lets brackets move freely.]

// =====================================================================================================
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

The notation extends: $np$, $nm$ and $nl$ mean "not positive", "not negative" and "not pleccative".

#example[Each line answers "what must I combine with $b$ to get $a$?"
  - *Different signs:* $+3 se -2 = +5$. You need enough $+$ to beat the $-2$ and have 3 left over. Check: $-2 cm +5 = +3$.
  - *Same sign, $a$ bigger:* $|5 se |2 = |3$. Top up by the difference. Check: $|2 cm |3 = |5$.
  - *Same sign, $a$ smaller:* $|1 se |2 = (nl, 1)$, that is $+1$ *or* $-1$. You must pull $|2$ back by 1, and either other sign does it. Check: $|2 cm +1 = |1$ and $|2 cm -1 = |1$.
  - *$a = 0$:* $0 se |2 = (nl, 2) = {+2, -2}$, the two *opposites* of $|2$.
]

#figure(
  doodle(size: 220, unit: 26, reach: 3, pts: (
    (armxy(2, 2), $b = |2$, COL.at(2)), (armxy(2, 1), $a = |1$, COL.at(2)),
    (armxy(0, 1), $+1$, COL.at(0)), (armxy(1, 1), $-1$, COL.at(1)),
  )),
  caption: [$|1 se |2$: two different numbers pull $|2$ back to $|1$.],
)

#theorem[One or two answers][$a se b$ always has at least one element, and never more than two.] // Lean: se_nonempty, se_ncard_le_two
#proof[
  + The five lines of the definition cover every case (both zero, one zero, different signs, same sign with $a$ bigger or equal, same sign with $a$ smaller), so there is always an answer.
  + Each line lists one number, except the two $ns_b$ lines, which list two. So never three. #h(1fr) $square$
]

#aside[*Why not just pick one opposite and call it "the negative"?* Say we chose an opposite $-x$ for every $x$. We'd want $-(-x) = x$. But the opposites of $+1$ are $|1$ and $-1$. Pick $|1$; its opposites are $+1$ and $-1$; pick one; and so on. Pairing off three rays two by two is impossible, so some number's opposite's opposite isn't itself (the book's `Arms.no_involutive_negation`).

Separation has a right identity, $0$ (since $a se 0 = a$), but no left identity.]

// =====================================================================================================
= Fusion

Fusion multiplies: the signs add in $ZZ_3$ and the sizes multiply. // Lean: tr
$
a fu b := cases(
  0 & if1 a = 0 "or" b = 0,
  (sg_a + sg_b, m_a times m_b) & "otherwise",
)
$

The identity of fusion is $+1$. Fusion is commutative and associative. // Lean: pOne_isIdentity, tr_comm, tr_assoc

#example[
  $-2 fu |3$: signs $1 + 2 = 3 = 0$, so $+$; sizes $2 times 3 = 6$. Answer: $+6$. \
  $-2 fu -2$: signs $1 + 1 = 2$, so $|$; answer $|4$. #h(1em) $|2 fu |2$: signs $2 + 2 = 4 = 1$, so $-$; answer $-4$.
]

#aside[Adding signs makes sense because the signs *are* turns: $+$ no turn, $-$ a third, $|$ two thirds. Fusing adds the turns and multiplies the sizes. The $0$ line is there because $emptyset$ has no turn to add.]

The sign of $a fu b$ (row $a$, column $b$), and the same table in $ZZ_3$:

#align(center, grid(columns: 2, column-gutter: 2em,
  optable($fu$, (i, j) => i + j),
  optable($+$, (i, j) => i + j, cell: numcell, head: k => $#k$),
))

// =====================================================================================================
= Diffusion

Diffusion undoes fusion: signs subtract, sizes divide. For $b eq.not 0$, // Lean: fi
$
a fi b := cases(
  0 & if1 a = 0,
  (sg_a - sg_b, m_a div m_b) & "otherwise",
)
$

#example[
  $+6 fi |3$: signs $0 - 2 = -2 = 1$, so $-$; sizes $6 div 3 = 2$. Answer: $-2$. Check: $-2 fu |3 = +6$. \
  $+1 fi -4 = |1/4$, the inverse of $-4$. Check: $-4 fu |1/4 = +1$.
]

#theorem[Exactly one answer][$(a fu b) fi b = a$, and every $a eq.not 0$ has exactly one inverse, $+1 fi a = (-sg_a, 1 / m_a)$.] // Lean: fi_tr, fi_pOne, tr_inv, inv_unique
#proof[
  + Fusion is associative (it's just adding turns and multiplying sizes, and both of those are).
  + So by the theorem on unique inverses, $a$ has at most one inverse.
  + $(-sg_a, 1 / m_a)$ is one: the turns add to $0$ and the sizes multiply to $1$. #h(1fr) $square$
]

#aside[Unlike separation, nothing is lost: to undo a turn there's exactly one turn back, and to undo a scaling exactly one scaling back. Diffusion has a right identity, $+1$, but no left identity ($+1 fi a$ is the inverse of $a$, not $a$).]

The sign of $a fi b$ (row $a$, column $b$), and the same table in $ZZ_3$:

#align(center, grid(columns: 2, column-gutter: 2em,
  optable($fi$, (i, j) => i - j),
  optable($-$, (i, j) => i - j, cell: numcell, head: k => $#k$),
))

// =====================================================================================================
= Logarithms: fusion becomes adding

A nonzero number is a sign and a positive size. Record both, and take the ordinary logarithm of the size:
$
log a := (sg_a, ln m_a) quad "in" ZZ_3 times RR.
$ // Lean: lg

#theorem[Fusion becomes adding][$log(a fu b) = log a + log b$ (signs added mod 3, logs added as usual), and two different numbers never have the same logarithm.] // Lean: lg_tr, lg_inj
#proof[
  + The sign of $a fu b$ is $sg_a + sg_b$: that's the first part.
  + The size is $m_a m_b$, and $ln(m_a m_b) = ln m_a + ln m_b$: that's the second part.
  + If $log a = log b$, the signs agree, and $ln m_a = ln m_b$ forces $m_a = m_b$ (the ordinary logarithm never repeats a value). #h(1fr) $square$
]

#example[
  $log(-2) = (1, ln 2)$ and $log(|3) = (2, ln 3)$. Adding: $(1 + 2, ln 2 + ln 3) = (0, ln 6)$, which is $log(+6)$. And indeed $-2 fu |3 = +6$.
]

#aside[*Why this matters:* a logarithm turns multiplying into adding, so it turns *powers* into *multiplying by the exponent*: $log(a^x)$ should be $x dot log a = (x sg_a, x ln m_a)$. The size part $x ln m_a$ makes sense for every real $x$. The sign part $x sg_a$ has to make sense *in $ZZ_3$*. That one condition decides which exponents work, and the next two sections are just this sentence worked out.]

// =====================================================================================================
= Powers <powers>

For a whole number $n$ (positive, zero or negative) and $a eq.not 0$, define // Lean: zpow
$
a^n := (n sg_a, m_a^n),
$
where $n sg_a$ is multiplication in $ZZ_3$. For $0$: $0^0 = +1$, and $0^n = 0$ for $n > 0$ ($0^n$ for $n < 0$ is not defined).

Equivalently, a power is repeated fusion, and a negative power is a diffusion:
$
a^0 = +1, quad a^(n+1) = a^n fu a, quad a^(-n) = +1 fi a^n.
$ // Lean: zpow_zero, zpow_succ, zpow_neg

#example[*$(-2)^5$, two ways.*
  + By the formula: sign $5 times 1 = 5 = 2$ (mod 3), so $|$; size $2^5 = 32$. Answer: $|32$.
  + By repeated fusion: $-2$, then $-2 fu -2 = |4$, then $|4 fu -2 = +8$, then $+8 fu -2 = -16$, then $-16 fu -2 = |32$. #h(1fr) ✓
]

#example[*$(|3)^(-2)$.* Sign $-2 times 2 = -4 = 2$ (mod 3), so $|$; size $3^(-2) = 1/9$. Answer: $|1/9$. \
  Check: $(|3)^2 = |3 fu |3 = -9$, and the inverse of $-9$ is $(-1, 1/9) = (2, 1/9) = |1/9$. #h(1fr) ✓
]

== The power table

Here are the powers of $+2$, $-2$ and $|2$, from $n = -2$ to $n = 7$. Each cell is coloured by its sign:

#{
  let ns = range(-2, 8)
  let mag(n) = if n >= 0 { $#calc.pow(2, n)$ } else { $1/#calc.pow(2, -n)$ }
  set text(size: 13pt)
  align(center, table(
    columns: (auto,) + (36pt,) * ns.len(), align: center + horizon, inset: (x: 2pt, y: 7pt),
    [$n$], ..ns.map(n => [$#n$]),
    ..range(3).map(s => ([$(#signs.at(s) 2)^n$],) +
      ns.map(n => table.cell(fill: tint.at(mod3(n * s)))[$#signs.at(mod3(n * s)) #mag(n)$])).flatten(),
  ))
}

And here are the signs alone, for $n = 0$ to $11$. Now the structure is plain: *the sign only depends on the remainder of $n$ on division by 3*, and the pattern repeats every three columns.

#{
  let ns = range(0, 12)
  align(center, table(
    columns: (auto,) + (28pt,) * ns.len(), align: center + horizon, inset: (x: 2pt, y: 6pt),
    [$n$], ..ns.map(n => text(size: 13pt)[$#n$]),
    ..range(3).map(s => ([sign of $(#signs.at(s) m)^n$],) + ns.map(n => signcell(mod3(n * s)))).flatten(),
  ))
} // Lean: zpow_sign_three_mul

#figure(
  {
    let r = 1.3
    let ps = range(0, 9).map(n => armxy(mod3(n), calc.pow(r, n)))
    doodle(size: 340, unit: 17, reach: 8,
      segs: range(8).map(n => (ps.at(n), ps.at(n + 1), (paint: luma(150), thickness: 0.7pt, dash: "dotted"))),
      pts: range(0, 9).map(n => (ps.at(n), $n = #n$, COL.at(mod3(n)))))
  },
  caption: [The powers of $(-, 1.3)$: each power turns a third further round and grows by $1.3$. The rays are visited in the order $+, -, |, +, -, |, dots$],
)

#theorem[Laws of exponents][For whole numbers $p$, $q$, $n$ and nonzero $a$, $b$:
$
a^(p+q) = a^p fu a^q, quad a^(p q) = (a^p)^q, quad (a fu b)^n = a^n fu b^n.
$] // Lean: zpow_add, zpow_mul, tr_zpow
#proof[Take logarithms. A number is a sign and a size, and the two parts never interact, so check each part on its own.
  + *Sizes:* these are the usual laws for powers of positive numbers: $m^(p+q) = m^p m^q$, $m^(p q) = (m^p)^q$ and $(m_a m_b)^n = m_a^n m_b^n$.
  + *Signs:* the three laws become $(p + q) sg = p sg + q sg$, $(p q) sg = q (p sg)$ and $n (sg_a + sg_b) = n sg_a + n sg_b$. These are ordinary arithmetic, done mod 3.
  + Both parts agree, so the numbers agree. #h(1fr) $square$
]

#aside[Two facts about $ZZ_3$ explain the whole table:
- *$3 = 0$.* Three equal turns make a whole turn, so *every cube is positive*: $(-2)^3 = +8$ and $(|2)^3 = +8$.
- *$2 = -1$.* Doubling a turn is the same as reversing it, so *a square has the sign of the inverse*: $(-2)^2 = |4$, and the inverse of $-2$ is $|1/2$. Both are on the $|$ ray. // Lean: zpow_two_sign
]

// =====================================================================================================
= Roots and fractional exponents

By the logarithm, $a^(p/q)$ should be $((p/q) sg_a, m_a^(p/q))$. The size is fine. The sign needs $p/q$ *as an element of $ZZ_3$*, which means dividing by $q$ mod 3.

#theorem[Which fractions work][Dividing by $q$ in $ZZ_3$ is possible exactly when $3$ does not divide $q$, and then it is the same as *multiplying* by $q$ (because $1 times 1 = 1$ and $2 times 2 = 4 = 1$). So for $3 divides.not q$:
$
a^(p/q) := (p q sg_a, m_a^(p/q)).
$]

#aside[So $1/2 = 2$, $1/4 = 4 = 1$, $1/5 = 5 = 2$ and so on, in $ZZ_3$. Only multiples of 3 have no inverse, because $3 = 0$ and you can't divide by $0$. That one fact is the whole story of roots on the Arms.]

== Square roots: always exactly one

$
sqrt(a) = a^(1/2) = (2 sg_a, sqrt(m_a)).
$ // Lean: sqrt_sq, sqrt_unique

#example[
  $sqrt(-1)$: sign $2 times 1 = 2$, so $|1$. Check: $|1 fu |1 = (4, 1) = (1, 1) = -1$. ✓ \
  $sqrt(|4)$: sign $2 times 2 = 4 = 1$, so $-2$. Check: $-2 fu -2 = |4$. ✓ \
  $sqrt(+9) = +3$, and *only* $+3$.
]

#theorem[Every number has exactly one square root][If $x fu x = a$, then $x = sqrt(a)$.] // Lean: sqrt_unique
#proof[
  + Write $x = (t, n)$. Then $x fu x = (2 t, n^2)$, so we need $2 t = sg_a$ and $n^2 = m_a$.
  + Multiply $2 t = sg_a$ by $2$: $4 t = 2 sg_a$, and $4 = 1$, so $t = 2 sg_a$. Only one sign works.
  + $n^2 = m_a$ with $n > 0$ forces $n = sqrt(m_a)$. Only one size works. #h(1fr) $square$
]

#aside[On ordinary numbers $+9$ has two square roots, $+3$ and $-3$, because $(-3)^2 = +9$. On the Arms that can't happen: $-3 fu -3 = |9$. There's no number other than $+1$ that squares to $+1$, so no "$plus.minus$".]

== Cube roots: three, or none

#theorem[Cubes are positive][$x fu x fu x$ always has sign $+$. So a number off the $+$ ray has no cube root, and $+m$ has exactly three: $+root(3, m)$, $-root(3, m)$ and $|root(3, m)$.] // Lean: cube_sign, no_cube_root
#proof[
  + $x fu x fu x = (3 t, n^3)$, and $3 t = 0$ in $ZZ_3$, whatever $t$ is.
  + So the cube has sign $+$. If $a$ is not on the $+$ ray, nothing cubes to it.
  + If $a = +m$, any sign $t$ works, with $n = root(3, m)$: three answers. #h(1fr) $square$
]

#example[$root(3, +8) = {+2, -2, |2}$. $root(3, -8)$ and $root(3, |8)$ don't exist.]

== Real exponents: only on the $+$ ray

#theorem[No real powers off $+$][For $a = (+, m)$, $a^x := (+, m^x)$ works for every real $x$, and $a^(x+y) = a^x fu a^y$. But for $a$ off the $+$ ray, there is *no* way to define $a^x$ for all real $x$ with $a^1 = a$ and $a^(x+y) = a^x fu a^y$.] // Lean: rpow_add, no_real_exponential
#proof[Suppose such powers existed for some $a$.
  + $1 = 1/3 + 1/3 + 1/3$, so the law gives $a = a^1 = a^(1/3) fu a^(1/3) fu a^(1/3)$.
  + That makes $a$ a cube, and every cube is positive.
  + So $a$ was on the $+$ ray after all. #h(1fr) $square$
]

== Common traps

- *$(a^3)^(1/3)$ is not always $a$.* $(-2)^3 = +8$, and $+8$ has three cube roots. $-2$ is one of them, but nothing singles it out.
- *$a^(1/3) fu a^(1/3) fu a^(1/3) = a$ needs $a$ on the $+$ ray.* Exponents with a 3 in the denominator only work there.
- *A negative power is not a "different kind" of inverse.* $a^(-1) = +1 fi a$ is *the* inverse; there is only one (see the next section).

// =====================================================================================================
= Pleconators <pleconators>

The Discord asked for a *second* multiplicative inverse. A *pleconator* $p$ of $a$ was meant to cancel both $a$ and its reciprocal:
$
p fu a = +1 quad "and" quad p fu (+1 fi a) = +1,
$
with the hope that pleccative exponents would produce it: "$a^(+b)$ is the numerator, $a^(-b)$ the denominator, $a^(|b)$ the pleconator".

#theorem[Pleconators only exist for $+1$][If $p fu a = +1$ and $p fu (+1 fi a) = +1$, then $a = +1$ (and $p = +1$).] // Lean: pleconator
#proof[
  + $p fu a = +1$ says $p$ is an inverse of $a$. Fusion is associative, so inverses are unique, so $p = +1 fi a$.
  + Put that into the second condition: $(+1 fi a) fu (+1 fi a) = +1$. So the inverse of $a$ squares to $+1$.
  + The only square root of $+1$ is $+1$. So $+1 fi a = +1$, and therefore $a = +1$. #h(1fr) $square$
]

#aside[*Where did the Discord derivation go?* BravoReturns wrote: from $a^(|b) fu a = a^(|b) fu a^(-b)$, divide by $a$... and was worried that dividing was illegal, since "there are two inverses of multiplication". That step is fine: fusion has exactly one inverse, proved above. So Quasar's conclusion is *forced*: any pleconator would have to equal $a^(-b)$, and then the second condition kills it.

*Is there a way out?* Only one: give up associativity of fusion (Pruh's suggestion of a non-associative product). Step 3 of the "inverses are unique" proof is the only place associativity is used, so without it two inverses *can* coexist. But the price is high: $a fu a fu a$ would depend on the brackets, so $a^3$ wouldn't even be defined, and every law of exponents goes with it.

This is the same trade the Arms already made for *combination*: two opposites per number, paid for with brackets that matter. Pleconators would be the same trade for fusion.]

== What survives: a three-way reciprocal

There *is* a true statement close to the pleconator, but it needs pleccative exponents, which need more room than the Arms (next section). Writing $P$ for the pleccative unit $|1$ and $P^2$ for the third one:
$
a fu a^P fu a^(P^2) = +1 quad "(in the Plane)",
$
because the exponents add up to $1 + P + P^2 = 0$. So $a^P$ is not a reciprocal of $a$, but $a^P$ and $a^(P^2)$ *share* the job: together they make $1/a$. Each one has size $1 / sqrt(a)$: it is a "turned square root of the reciprocal".

// =====================================================================================================
= Pleccative exponents: $2^(|1)$ <beyond>

On the Arms there is no pleccative exponent: no rule turns $cm$ into $fu$ (the book's `Arms.no_exponential`). The proof is the pleconator argument in disguise:
+ If $E$ turned combining into fusing, then $E(+1) fu E(|1) = E(0) = +1$ and $E(+1) fu E(-1) = +1$.
+ Inverses for fusion are unique, so $E(|1) = E(-1)$.
+ But $E(|1) fu E(-1) = E(|1 cm -1) = E(0) = +1$, so $E(|1)$ squares to $+1$ and is $+1$. Everything collapses to $+1$.

To get a real answer we have to *widen the numbers*. BravoReturns's idea: let $P$ be the $3 times 3$ matrix that cycles the three signs, so $P^3 = I$, and define
$
2^(|1) := e^((ln 2) P) = sum_(n=0)^infinity ((ln 2)^n P^n) / n!.
$
The powers $P^n$ cycle $I, P, P^2, I, P, P^2, dots$, so the series sorts itself into three piles:
$
e^(x P) = F_0(x) I + F_1(x) P + F_2(x) P^2, quad F_k (x) = sum_(n equiv k space (mod 3)) x^n / n!.
$

#example[*$2^(|1)$, computed.* With $x = ln 2$:
$
F_0 = #num(Fk(0, L2), d: 5), quad F_1 = #num(Fk(1, L2), d: 5), quad F_2 = #num(Fk(2, L2), d: 5).
$
So $2^(|1) approx #num(Fk(0, L2), d: 5) I + #num(Fk(1, L2), d: 5) P + #num(Fk(2, L2), d: 5) P^2$, exactly BravoReturns's numbers.
]

#aside[*Is the Taylor series allowed?* (Pruh's question.) Yes, because nothing pleccative is being assumed: $P$ is an ordinary matrix, and $e^M = sum M^n / n!$ converges for every matrix $M$. That's also fireee's objection: the answer lives among matrices $a I + b P + c P^2$, not among Arms numbers. To learn something we have to ask what those matrices *are*.]

== Three facts about $2^(|1)$, each with a one-line reason

#theorem[The coefficients add up to 2][$F_0 + F_1 + F_2 = 2$ exactly, at $x = ln 2$. In general $F_0(x) + F_1(x) + F_2(x) = e^x$.]
#proof[Put $P = 1$ (that's what $P$ does to the vector $(1, 1, 1)$). The series becomes $sum x^n / n! = e^x = 2$. #h(1fr) $square$]

#theorem[In the Plane, $2^(|1)$ has size exactly $1 / sqrt(2)$][Putting $P = omega$, the Plane's pleccative unit $-1/2 + (sqrt(3)/2) i$, gives $2^(|1) approx #num(Fk(0, L2) - Fk(1, L2) / 2 - Fk(2, L2) / 2, d: 4) + #num((Fk(1, L2) - Fk(2, L2)) * calc.sqrt(3) / 2, d: 4) i$, and in general
$
a^(|1) = e^(omega ln a) = a^(-1/2) (cos(sqrt(3)/2 ln a) + i sin(sqrt(3)/2 ln a)).
$]
#proof[
  + $e^(omega ln a) = e^((-1/2) ln a) dot e^(i (sqrt(3)/2) ln a)$, splitting $omega$ into its two parts.
  + The first factor is $a^(-1/2)$, a positive size; the second is a pure turn (Euler's formula).
  + For $a = 2$: size $2^(-1/2) = 1/sqrt(2) approx #num(1 / calc.sqrt(2))$, turned by $sqrt(3)/2 ln 2 approx #num(calc.sqrt(3) / 2 * L2)$ radians. #h(1fr) $square$
]

#theorem[Cubic Pythagoras][$F_0^3 + F_1^3 + F_2^3 - 3 F_0 F_1 F_2 = 1$ for every $x$. (At $x = ln 2$: #num(calc.pow(Fk(0, L2), 3) + calc.pow(Fk(1, L2), 3) + calc.pow(Fk(2, L2), 3) - 3 * Fk(0, L2) * Fk(1, L2) * Fk(2, L2), d: 10).)]
#proof[
  + The left side is the determinant of the matrix $e^(x P)$ (write out the $3 times 3$ cyclic matrix and expand).
  + For any matrix, $det e^M = e^("trace" M)$.
  + $P$ has zeros on its diagonal, so its trace is $0$, and the determinant is $e^0 = 1$. #h(1fr) $square$
]

#aside[*This is Euler's formula, three-armed.* The ordinary one is the same construction with a $2 times 2$ matrix $J$ that turns a quarter turn ($J^4 = I$, $J^2 = -I$): $e^(theta J) = cos theta I + sin theta J$, and the determinant argument gives $cos^2 + sin^2 = 1$. With the third-of-a-turn matrix $P$ you get three functions instead of two, and a cubic identity instead of a square one. Even the derivatives cycle like sine and cosine: $F'_0 = F_2$, $F'_1 = F_0$, $F'_2 = F_1$.

*And you get the ordinary $i$ back.* In the Plane, $i = (omega - omega^2) / sqrt(3)$, so $e^(i theta) = e^(theta (P - P^2) / sqrt(3))$ with $P = omega$: Euler's formula comes out of the three arms.]

#figure(
  stack(spacing: 6pt,
    plot(((x => Fk(0, x), COL.at(0)), (x => Fk(1, x), COL.at(2)), (x => Fk(2, x), COL.at(1))), -3, 2.1, -3.2, 3.4),
    text(size: 12pt)[#text(fill: COL.at(0))[$F_0$ (coefficient of $I$)] #h(1em) #text(fill: COL.at(2))[$F_1$ (of $P = |$)] #h(1em) #text(fill: COL.at(1))[$F_2$ (of $P^2$)]]),
  caption: [The three parts of $e^(x P)$. To the right they all grow like $e^x / 3$; to the left they wave around each other like a three-phase cosine.],
)

#figure(
  {
    let z = addxy(armxy(0, Fk(0, L2) - Fk(2, L2)), armxy(2, Fk(1, L2) - Fk(2, L2)))
    let zb = addxy(armxy(0, Fk(0, L2) - Fk(2, L2)), armxy(1, Fk(1, L2) - Fk(2, L2)))
    doodle(size: 300, unit: 95, reach: 1, rings: (1 / calc.sqrt(2),), pts: (
      (armxy(0, 1), $+1$, COL.at(0)), (armxy(0, 0.5), $2^(-1)$, luma(90)),
      (z, $2^P$, COL.at(2)), (zb, $2^(P^2)$, COL.at(1)),
    ))
  },
  caption: [In the Plane: $2^P$ and its mirror $2^(P^2)$ both lie on the dashed circle of radius $1 / sqrt(2)$, and $2 times 2^P times 2^(P^2) = 1$. Neither equals $2^(-1) = 1/2$.],
)

#aside[*fireee's question: is there a base that makes $a^(|1)$ nice?* From the formula, $a^(|1)$ points straight along a ray when the turn $sqrt(3)/2 ln a$ is a multiple of a third of a turn, $2 pi / 3$. The first time is
$
a = e^(4 pi / (3 sqrt(3))) approx #num(calc.exp(4 * calc.pi / (3 * calc.sqrt(3))), d: 3), quad "and then" quad a^(|1) = a^(-1/2) omega approx | #num(calc.exp(-2 * calc.pi / (3 * calc.sqrt(3))), d: 4).
$
For that base the pleccative power is an honest Arms number, sitting on the $|$ ray.]

// =====================================================================================================
= Patterns in the tables <patterns>

#text(size: 14pt)[_Originally quarantined as "too scary for the general public". They turn out to be friendly: every pattern here is arithmetic mod 3, and each one says something about the numbers._]

Throughout, the row is $i$ and the column is $j$. The fusion table is $F = i + j$ and the diffusion table is $D = i - j$.

== Every sign once in every row and column

#align(center, grid(columns: 2, column-gutter: 3em,
  labelled[fusion: every row has $+, -, |$ once][#grid3((i, j) => i + j)],
  labelled[combination of unit numbers][#table(
    columns: (40pt,) * 4, rows: (30pt,) * 4, align: center + horizon,
    $cm$, ..signs.map(s => [$#s 1$]),
    ..range(3).map(i => ([$#signs.at(i) 1$],) + range(3).map(j => if i == j { table.cell(fill: tint.at(i))[$#signs.at(i) 2$] } else { [$0$] })).flatten(),
  )],
))

#aside[A table where every row and column contains each entry exactly once is a *Latin square*. For fusion it says: whatever $a$ and $c$ are, $a fu x = c$ has exactly one solution sign. For combination of unit numbers the table is mostly $0$: $+1$ is cancelled by two different numbers, which is the two opposites again.]

== Diffusion is fusion in a mirror

#align(center, grid(columns: 3, column-gutter: 2em, align: horizon,
  labelled[$F$][#grid3((i, j) => i + j)],
  labelled[$D$][#grid3((i, j) => i - j)],
  labelled[$F$ with the $-$ and $|$ columns swapped][#grid3((i, j) => i + mod3(-j))],
))

#aside[$D(i, j) = i - j = i + (-j)$, and $-j$ swaps $1$ and $2$: dividing by $b$ is multiplying by $b$'s inverse, whose sign is $b$'s mirror.]

== Adding and subtracting the tables

#align(center, grid(columns: 4, column-gutter: 1.5em,
  labelled[$F + D = 2 i$][#grid3((i, j) => 2 * i)],
  labelled[$F - D = 2 j$][#grid3((i, j) => 2 * j)],
  labelled[$2 i + 2 j = 2 F$][#grid3((i, j) => 2 * (i + j))],
  labelled[$2 i - 2 j = 2 D$][#grid3((i, j) => 2 * (i - j))],
))

#aside[$F + D = (i + j) + (i - j) = 2 i$ depends only on the row, and $F - D = 2 j$ only on the column. Then $2 i + 2 j = 2 (i + j)$ is twice the fusion table: the sign of $(a fu b)^2$. So *yes, "$fu + fu$" is an exponent table*: $F + F = (F + D) + (F - D) = 2 F$, the table for squaring a product.]

== Multiples of the fusion table are power tables

Adding $F$ to itself $n$ times gives $n F$, the sign table of $(a fu b)^n$:

#align(center, grid(columns: 5, column-gutter: 1.2em,
  ..range(5).map(n => labelled[$#n F$: $(a fu b)^#n$][#grid3((i, j) => n * (i + j), cs: 26pt)]),
))

#aside[Read left to right: $0 F$ is all $+$ (everything to the power 0 is $+1$). $1 F$ is fusion. $2 F$ is fusion with $-$ and $|$ swapped (squaring mirrors). $3 F$ is all $+$ again (cubes are positive). $4 F = F$: the cycle repeats every three powers. This is the law $(a fu b)^n = a^n fu b^n$ seen on signs alone.]

== The diagonal is the squares

The diagonal of $F$ is $i + i = 2 i$: $+$, $|$, $-$. That's the sign of $a fu a = a^2$, and it is the mirror of the row labels $+, -, |$. Squaring swaps $-$ and $|$ and fixes $+$.

== Each row multiplies out to $+$

Fuse the three entries of any row: their signs add to $i + (i + 1) + (i + 2) = 3 i + 3 = 0$. So
$
+1 fu -1 fu |1 &= +1, a fu (a fu -1) fu (a fu |1) &= (+, m_a^3) quad "for any" a eq.not 0.
$

#aside[This is the fusion version of the *balanced triple*: in a flat sum, $+a$, $|a$ and $-a$ cancel. For fusion, the three turns of a number multiply to a positive number. It is the Arms' shadow of $a fu a^P fu a^(P^2) = +1$ from @pleconators.]

== The mirror changes nothing

Swap $-$ and $|$ everywhere, in the labels *and* the entries. The fusion table comes out the same:

#align(center, grid(columns: 2, column-gutter: 3em,
  labelled[fusion][#optable($fu$, (i, j) => i + j, cs: 30pt)],
  labelled[relabelled: rows and columns in the order $+, |, -$][#table(
    columns: (30pt,) * 4, rows: (30pt,) * 4, align: center + horizon,
    $fu$, ..(0, 2, 1).map(k => signs.at(k)),
    ..(0, 2, 1).map(i => (signs.at(i),) + (0, 2, 1).map(j => signcell(mod3(i + j)))).flatten(),
  )],
))

#aside[Look closely: in the right table, the row for $|$ reads $|, -, +$ against the columns $+, |, -$; swap every $-$ and $|$ and you get the row for $-$ in the left table. Nothing in the rules can tell $-$ from $|$: the mirror respects fusion (and combination). That's why the sign numbering in this document ($- = 1$, $| = 2$) and the book's ($| = 1$, $- = 2$) give the same mathematics.]
