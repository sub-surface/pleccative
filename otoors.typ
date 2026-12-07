// =====================================================================================================
//  An analysis of triaxial arithmetic
//  by Otoor, with the help of |Pleccation Hub. Annotated edition.
//
//  This is a LIVING DOCUMENT. The main text is Otoor's (the community's human work). Around it:
//     ✓ Works         the text is right, and Lean has checked it
//     ✗ Needs fixing  something in the text is wrong or missing; the box says exactly what
//     ◇ Proposal      a suggestion from the review, NOT yet agreed by the community
//     ? Open          a question nobody has answered yet
//
//  Every claim marked "✓ Lean" is proved in lean/OtoorsTypst.lean; the names in #lean(...) are checked
//  both ways by tools/otoors_cert.py, which also writes the certificate printed at the end.
//  Every table, number and picture is computed here from the definitions, so none can be mistyped.
//
//  Compile:  typst compile otoors.typ
//  Conventions (Otoor's): signs + = 0, − = 1, | = 2.  In every table the COLUMN is a, the ROW is b.
// =====================================================================================================

#let stopselect = "STOP SELECTING EVERYTHING!!!!"

#set text(size: 17pt)
#set page(height: auto, margin: 1.6cm)
#set par(first-line-indent: 1.5em, linebreaks: "optimized", justify: false)
#set enum(indent: 1.5em)
#set list(indent: 1.5em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => { if it.numbering != none { pagebreak(weak: true) }; v(0.4em); it; v(0.2em) }

// ---------------------------------------------------------------------------- symbols (Otoor's)
#let arbo = $bowtie.filled$    // an arbitrary operation
#let arbi = $bowtie.stroked$   // ... and its inverse
#let cm = $plus.o$             // combination
#let se = $minus.o$            // separation
#let fu = $times.o$            // fusion
#let fi = $div.o$              // diffusion
#let sg = $sigma$              // the sign of a number: sg_a
#let ns = $not sigma$          // "not the sign of": ns_b is either sign other than sg_b
#let np = $accent(+, circle)$  // "not positive"
#let nm = $accent(-, circle)$  // "not negative"
#let nl = $accent(|, circle)$  // "not pleccative"
#let iden(x) = $epsilon_#x$    // the identity of an operation
#let iff = $arrow.double.l.r$  // if and only if
#let if1 = "if"

#let xp = $accent(+,hat)$      // uniaxial positive
#let xm = $accent(-,hat)$      // uniaxial negative
#let xpm = $accent(plus.minus,hat)$ //uniaxial positive or negative
#let xvn = $accent(n,hat)$     // uniaxial n
#let xvm = $accent(m,hat)$     // uniaxial m

// ---------------------------------------------------------------------------- signs, colours, tables
#let signs = ($+$, $-$, $|$)                                       // index = the sign's number in Z_3
#let COL = (rgb("#E5262D"), rgb("#1F5FFF"), rgb("#12A150"))        // +, −, |
#let tint = COL.map(c => c.lighten(82%))
#let mod3(x) = calc.rem-euclid(x, 3)
#let mod9(x) = calc.rem-euclid(x, 9)
#let signcell(k) = table.cell(fill: tint.at(k))[#signs.at(k)]
#let numcell(k) = table.cell(fill: tint.at(k))[$#k$]
// Otoor's convention: the COLUMN is a, the ROW is b, the entry is f(a, b), reduced mod 3.
#let otable(corner, f, cell: signcell, head: k => signs.at(k), cs: 34pt) = table(
  columns: (cs,) * 4, rows: (cs,) * 4, align: center + horizon,
  corner, ..range(3).map(head),
  ..range(3).map(b => (head(b),) + range(3).map(a => cell(mod3(f(a, b))))).flatten(),
)
#let grid3(f, cell: signcell, cs: 30pt) = table(
  columns: (cs,) * 3, rows: (cs,) * 3, align: center + horizon,
  ..range(3).map(b => range(3).map(a => cell(mod3(f(a, b))))).flatten(),
)
#let labelled(lab, body) = align(center, stack(spacing: 6pt, body, text(size: 13pt, lab)))
#let pair(..xs) = align(center, grid(columns: xs.pos().len(), column-gutter: 2em, align: horizon, ..xs.pos()))

// The nine signs (§6): ninths of a turn. The old signs are 0, 3, 6.
#let ninename = ($+1$, $eta$, $mu$, $-1$, $-eta$, $-mu$, $|1$, $|eta$, $|mu$)
#let ninecol(k) = {
  let q = calc.quo(k, 3)
  let r = calc.rem(k, 3)
  if r == 0 { COL.at(q) } else { color.mix((COL.at(q), 3 - r), (COL.at(calc.rem(q + 1, 3)), r)) }
}
#let ninecell(k) = table.cell(fill: ninecol(mod9(k)).lighten(80%))[#ninename.at(mod9(k))]

// ---------------------------------------------------------------------------- blocks
#let aside(body) = block(fill: luma(243), inset: 12pt, radius: 3pt, width: 100%, text(size: 14pt, body))
#let theorem(name, body) = block(stroke: (left: 2.5pt + luma(140)), inset: (left: 12pt, y: 5pt), width: 100%)[*#name.* #body]
#let proof(body) = block(inset: (left: 12pt), text(size: 15pt)[_Proof._ #body])
#let example(body) = block(stroke: 0.6pt + luma(190), inset: 10pt, radius: 3pt, width: 100%)[#text(fill: luma(90))[*Example.*] #body]
#let num(x, d: 4) = str(calc.round(x, digits: d))
#let callout(label, col, body) = block(width: 100%, inset: (left: 12pt, rest: 10pt), stroke: (left: 3pt + col),
  fill: col.lighten(93%), radius: (right: 3pt), text(size: 14pt)[#text(fill: col.darken(25%), weight: "bold", label) #h(0.2em) #body])
#let works(body) = callout("✓ Works.", rgb("#12A150"), body)
#let fix(body) = callout("✗ Needs fixing.", rgb("#D9822B"), body)
#let proposal(body) = callout("◇ Proposal.", rgb("#1F5FFF"), body)
#let openq(body) = callout("? Open question.", rgb("#8E44AD"), body)
// A Lean citation. tools/otoors_cert.py checks every name here exists in lean/OtoorsTypst.lean.
#let lean(..names) = box(inset: (x: 4pt, y: 2pt), radius: 2pt, fill: rgb("#E9F5EC"),
  text(size: 10pt, fill: rgb("#2E6B3A"))[✓ Lean: #names.pos().map(n => raw(n)).join(", ")])

// ---------------------------------------------------------------------------- pictures
// Rays: + at 30°, − at 150°, | at 270° (each sign a third of a turn further round).
#let ANG = (30deg, 150deg, 270deg)
#let armxy(k, r) = (r * calc.cos(ANG.at(k)), r * calc.sin(ANG.at(k)))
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
// n rays from a centre: for the uniaxial/triaxial comparisons and the nine signs.
#let rays(n, size: 190, len: 66, start: 30deg, col: k => black, lab: k => [], thick: k => 1.4pt) = box(width: size * 1pt, height: size * 1pt, {
  let c = size / 2
  for k in range(n) {
    let ang = start + k * 360deg / n
    place(top + left, line(start: (c * 1pt, c * 1pt), end: ((c + len * calc.cos(ang)) * 1pt, (c - len * calc.sin(ang)) * 1pt), stroke: thick(k) + col(k)))
    let lx = c + (len + 17) * calc.cos(ang)
    let ly = c - (len + 17) * calc.sin(ang)
    place(top + left, dx: lx * 1pt - 16pt, dy: ly * 1pt - 8pt, box(width: 32pt, align(center, text(size: 12pt, fill: col(k), lab(k)))))
  }
})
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
// A commutative square: going round either way gives the same answer.
#let csquare(tl, tr, bl, br, top, left, right, bottom) = align(center, grid(
  columns: 3, align: center + horizon, column-gutter: 10pt, row-gutter: 12pt,
  tl, $limits(arrow.long)^#top$, tr,
  [$arrow.b$ #text(size: 12pt, left)], [], [$arrow.b$ #text(size: 12pt, right)],
  bl, $limits(arrow.long)^#bottom$, br,
))

// e^{xP} = F0(x) + F1(x) P + F2(x) P²  (P = the cyclic shift, P³ = 1). Closed forms from the series.
#let Fk(k, x) = (calc.exp(x) + 2 * calc.exp(-x / 2) * calc.cos(calc.sqrt(3) * x / 2 - 2 * calc.pi * k / 3)) / 3
#let L2 = calc.ln(2)
// tug-of-war numbers in the scripts: none = 0, (s, m) = sign s (0 +, 1 −, 2 |), size m
#let tcm(a, b) = {
  if a == none { return b }
  if b == none { return a }
  let (s, m) = a
  let (t, n) = b
  if s == t { return (s, m + n) }
  if calc.abs(m - n) < 1e-9 { return none }
  if n < m { (s, m - n) } else { (t, n - m) }
}
#let cfibs(a, b, N) = { let xs = (a, b); for i in range(N - 2) { xs.push(tcm(xs.at(-1), xs.at(-2))) }; xs }

// =====================================================================================================

#align(center)[
  #text(size: 30pt)[*An analysis of triaxial arithmetic*] \
  #v(2pt)
  #text(size: 14pt)[Written by Otoor with the help of |Pleccation Hub] \
  #text(size: 12pt, fill: luma(90))[Annotated edition: review notes, proposals and a Lean certificate]
]

#v(0.6em)
#outline(depth: 1, title: [Contents])

#heading(level: 2, numbering: none, outlined: false)[How to read this edition]

This is a living document. The main text is Otoor's. Around it are four kinds of box: #text(fill: rgb("#12A150"))[*✓ Works*] (the text is right; a green tag like #lean("cm_comm") names the theorem in `lean/OtoorsTypst.lean` that checks it), #text(fill: rgb("#D9822B"))[*✗ Needs fixing*] (what is wrong, and how to mend it), #text(fill: rgb("#1F5FFF"))[*◇ Proposal*] (from the review, *not yet agreed*: argue with it!) and #text(fill: rgb("#8E44AD"))[*? Open question*] (nobody knows yet).

#heading(level: 2, numbering: none, outlined: false)[At a glance: the state of the draft]

#figure(
  text(size: 13pt, table(
    columns: (auto, 1fr), inset: 6pt, align: (left, left),
    table.header([*section*], [*status*]),
    [1. Numbers], [✓ all correct],
    [2. Operations], [✓ identities; ✗ inverse operations should use "$in$" (separation gives a set); ✗ one wrong case in "multi-valued"],
    [3. Combination, separation], [✓ combination; ✗ separation is missing the case $a = 0$],
    [4. Fusion, diffusion], [✓ definitions, tables and *all the distributive laws* (a real result!); ✗ small slips in the proofs; ✗ the $0$ cases],
    [5. Exponentiation], [✓ repeated fusion and the sign table; ✗ $a^b = exp(a fu ln b)$ cannot work (three separate reasons)],
    [6. $eta$ and $mu$], [✓ BravoReturns's reasoning is right: they are the triaxial $i$],
    [7. Categories], [◇ new: why no exponential can exist, and what exponents really are],
    [8. Patterns], [✓ every table correct; the meaning: *they are squares*],
    [9. Constants], [◇ new: $phi$, Fibonacci and Binet on the axes; the plastic number is the three-armed golden ratio],
    [10. Leaving the axes], [◇ where $pi$ and Euler come in, and Euler from the Fibonacci side (planar: kept apart)],
  )),
  caption: [What works and what doesn't in Otoor's draft.],
)

#heading(level: 2, numbering: none, outlined: false)[The whole document in one picture]

A triaxial number is a *turn* (its sign: $0$, $1$ or $2$ thirds of a turn) and a *size*. Everything below is one of three ingredients, one bridge, or one of two walls:

#block(stroke: 1pt + luma(170), inset: 12pt, radius: 4pt, width: 100%, text(size: 14pt)[
- *Turns and sizes.* Fusion adds turns and multiplies sizes, so the nonzero numbers under $fu$ are just $ZZ_3 times RR$ (through $log$). Powers, roots, logs, exponent pairs, $eta$, $mu$ and every sign table are facts about this one group (Sections 5, 6, 8).
- *Combination*, the tug of war, is the one operation that isn't a group: brackets matter (Section 3).
- *The bridge:* fusing by any nonzero number is a symmetry of combination (distributivity, Section 4). That is why Fibonacci, Binet's formula and the plastic number work on the axes (Section 9).
- *Wall 1:* combination has no shadow in any group, so no $exp$ or $ln$ can turn $cm$ into $fu$ (Section 7).
- *Wall 2:* with three signs, or nine, or any finite number, *a size can never become a turn*. So powers of positive numbers stay positive, $2^(|1)$ has to leave the axes, and $pi$ appears exactly when the turns become a circle (Sections 7, 10).
])

And almost every result is *the three-armed copy of a real-line fact*:

#figure(
  text(size: 13pt, table(
    columns: (auto, 1fr, 1fr), inset: 5pt, align: (left, left, left),
    table.header([], [*real line*: 2 signs], [*axes*: 3 signs]),
    [forgets the sign], [squaring], [cubing],
    [needs a new number], [$sqrt(-1) = i$: 4 directions], [$root(3, -1) = eta$: 9 directions],
    [one step of turning], [$-1$, half a turn], [$-1$, a third of a turn],
    [golden equation], [$x^2 = x + 1$: $phi, psi$, one per side], [$x^3 = x cm 1$: $rho, -kappa, |kappa$, one per ray],
    [its sequence], [Fibonacci], [Padovan],
    [shrinking powers], [flip between 2 sides], [turn through 3 rays],
    [doubling $2 cos theta$], [swaps a pair (pentagon)], [cycles a triple (nonagon)],
    [adding], [brackets don't matter], [brackets matter],
  )),
  caption: [The Rosetta table: the same ideas with two arms and with three.],
) <rosetta>

#heading(level: 2, numbering: none, outlined: false)[Symbols used in this document]

#figure(
  text(size: 13pt, table(
    columns: (auto, auto, auto, auto),
    align: (left, center, left, center),
    inset: 6pt,
    table.header([*operation*], [*symbol*], [*identity*], [*inverse*]),
    [addition], [$a + b$], [$0$], [subtraction],
    [subtraction], [$a - b$], [$0$ (right only)], [addition],
    [multiplication], [$a times b$], [$xp 1$], [division],
    [division], [$a div b$], [$xp 1$ (right only)], [multiplication],
  )),
  caption: [Basic uniaxial operations],
)
#figure(
  text(size: 13pt, table(
    columns: (auto, auto, 1fr, auto, auto),
    align: (left, center, left, center, center),
    inset: 6pt,
    table.header([*operation*], [*symbol*], [*analogous to...*], [*identity*], [*inverse*]),
    [combination], [$a cm b$], [uniaxial addition], [$0$], [separation],
    [separation], [$a se b$], [uniaxial subtraction], [$0$ (right only)], [combination],
    [fusion], [$a fu b$], [uniaxial multiplication], [$+1$], [diffusion],
    [diffusion], [$a fi b$], [uniaxial division], [$+1$ (right only)], [fusion],
  )),
  caption: [Basic triaxial operations],
)
#figure(
  text(size: 13pt, table(
    columns: (auto, 1fr),
    align: (center, left),
    inset: 6pt,
    table.header([*symbol*],[*meaning*]),
    [$sg_a$],[the sign of a triaxial number $a$],
    [$m_a$],[the magnitude of triaxial number $a$],
    [$+x$],[a positive triaxial number $x$],
    [$-x$],[a negative triaxial number $x$],
    [$|x$],[a pleccative triaxial number $x$],
    [$xp x$],[a positive uniaxial number $x$],
    [$xm x$],[a negative uniaxial number $x$],
    [$xpm x$],[a positive or negative uniaxial number $x$],
    [$ZZ$],[the set of integers],
    [$RR$],[the set of real numbers],
    [$RR^+$],[the set of positive real numbers],
    [$RR^p$],[the set of triaxial real numbers (may be notated $RR^(+,-,|)$)],
    [$emptyset$],[an empty set containing no elements],
    [$SS_x$],[a set modulo $x$],
    [$x in SS$],[$x$ is a member of the set $SS$],
    [$forall x : ...$],[for every $x$, it is the case that ...],
    [$exists x : ...$],[there exists some $x$ such that ...],
    [$not x$],["not $x$", "it is not the case that $x$"],
    [$arbo$],[any arbitrary binary operation],
    [$arbi$],[the inverse of $arbo$],
    [$iden(arbo)$],[the identity element of some binary operation $arbo$],
    [$eta, mu$],[the cube roots of $-1$ and $|1$ (Section 6)],
    [$phi, psi$],[the golden ratio $(1 + sqrt(5)) slash 2$ and its partner (Section 9)],
    [$rho, kappa$],[the plastic number $approx 1.3247$ and its partner $approx 0.6823$ (Section 9)],
  )),
  caption: [Basic symbols]
)

#aside[*Small notes on the symbols.* $SS_x$ is never used: the document writes $ZZ_3$ for the integers mod 3, which is the standard name. The row for $eta$ and $mu$ is new in this edition.]

// =================================================================

= Defining triaxial numbers

Any nonzero triaxial number $a$ can be represented as an ordered pair $(sg_a,m_a)$ of a sign $sg_a in {+,-,|}$ and a magnitude $m_a in RR^+$. The signs ${+,-,|}$ are isomorphic to $ZZ_3$, the integers modulo 3.
$
+ = 0, quad - = 1, quad | = 2.
$

The triaxial number $0$ is a signless number and is represented as the ordered pair $(emptyset,0)$. Any number with magnitude $m_x = 0$ is agreed to be $(emptyset,0)$. We'll show later that there is no functional difference between $+0, -0, "and" |0$.

We define equivalence of two numbers like so:

$
a = b iff (m_a = m_b = 0) or lr(([sg_a = sg_b] and [m_a = m_b]), size: #150%)
$

Meaning two numbers $a$ and $b$ are equal if and only if a) their magnitudes are both zero, or b) their signs are the same and their magnitudes are the same.

#figure(
  doodle(size: 240, unit: 24, pts: (
    (armxy(0, 3), $+3$, COL.at(0)), (armxy(1, 2), $-2$, COL.at(1)), (armxy(2, 4), $|4$, COL.at(2)), ((0, 0), $0$, black),
  )),
  caption: [Three axes meeting at $0$. Each sign is a third of a turn further round: $+$, then $-$, then $|$.],
)

#works[All of it. #lean("ANum", "Sign") The promise "we'll show later that $+0$, $-0$ and $|0$ are the same" is already kept by the equality rule just above: they all have magnitude $0$, so they are equal. Nothing later is needed (in Lean there is simply one number $0$).]

#aside[*Why number the signs mod 3?* Because the signs behave like turns. A third of a turn, three times, brings you back to where you started, just as $1 + 1 + 1 = 0$ in $ZZ_3$. Keep this picture in mind: almost everything below is "add the turns, multiply the sizes".]

// =================================================================

= Defining operations

== Identity element of an operation

Before defining an operation over triaxial numbers, we first need to set rules for how operations should behave in the first place.

Let $a arbo b$ be any binary operation (an operation that takes in two numbers and returns one number). This operation has an identity $iden(arbo)$ if there is a number that satisfies this property:
$
a arbo iden(arbo) = iden(arbo) arbo a = a
$

If only the case $a arbo iden(arbo) = a$ holds, $iden(arbo)$ is a right identity. Likewise, if only $iden(arbo) arbo a = a$ holds, then $iden(arbo)$ is a left identity.

#theorem[An operation cannot have multiple two-sided identities][If $iden(arbo)_1$ and $iden(arbo)_2$ are both two-sided identities, it must be the case that $iden(arbo)_1 = iden(arbo)_2$.]
#proof[
  + $a arbo iden(arbo)_1 = iden(arbo)_1 arbo a = a$
  + $iden(arbo)_2 arbo b = b arbo iden(arbo)_2 = b$
  + $"Let" a=iden(arbo)_2 "and" b=iden(arbo)_1$
  + $iden(arbo)_2 arbo iden(arbo)_1 = iden(arbo)_1 arbo iden(arbo)_2 =iden(arbo)_2$
  + $iden(arbo)_2 arbo iden(arbo)_1 = iden(arbo)_1 arbo iden(arbo)_2 = iden(arbo)_1$
  + $iden(arbo)_1 = iden(arbo)_2$
]

#works[The theorem and the proof. #lean("IsIdentity", "identity_unique") In words: steps 4 and 5 compute the same thing twice, once using that $iden(arbo)_1$ is an identity and once using $iden(arbo)_2$, so the two answers must agree. Notice it needs *both sides*: for one-sided identities the argument breaks, and indeed separation and diffusion have right identities but no left ones.]

== Inverse of an operation

A binary operation $a arbo b$ has an inverse operation $a arbi b$ if there exists some operation that holds true for each of the following:
$
forall a,b,c :& a arbo b = c iff c arbi b = a\
forall a :& a arbi a = iden(arbo)\
forall a :& a arbo (iden(arbo) arbi a) = iden(arbo)
$

#fix[Separation sometimes gives *two* answers (next section), so $c arbi b$ is a *set*, and the conditions should say "is one of":
$
a arbo b = c iff a in c arbi b, quad quad a arbi a = {iden(arbo)}, quad quad a arbo x = iden(arbo) "for every" x in iden(arbo) arbi a.
$
With that change, all three hold for combination/separation #lean("mem_se", "se_self", "se_zero_left") and for fusion/diffusion #lean("fi_fu", "fu_inv").]

#proposal[Add one more theorem here, because it explains the whole document:

#theorem[If brackets don't matter, inverses are unique][If $arbo$ is associative and has identity $iden(arbo)$, and $x arbo a = iden(arbo)$ and $a arbo y = iden(arbo)$, then $x = y$.] #lean("inverse_unique")
#proof[$x = x arbo iden(arbo) = x arbo (a arbo y) = (x arbo a) arbo y = iden(arbo) arbo y = y$. The middle step is the only place brackets move.]

*Fusion* is associative, so every number has exactly one fusion-inverse. *Combination* is not associative, and every number has *two* opposites. The third step is exactly where it fails.]

== Multi-valued operations

An equation $a arbo b = c$ may return multiple values for $c$. So far, this happens only with separation (discussed more in depth later); $a se b$ where $s_a eq.not s_b$ and $m_a < m_b$ will return the value $(ns_b,m_b-m_a)$, where $ns_b$ means "not the sign of $b$". The symbols $np, nm, "and" nl$ can be used to mean "not positive", "not negative", and "not pleccative" respectively.

#fix[The two-answer case is the *same* sign: $sg_a = sg_b$ and $m_a < m_b$ (also $s_a$ should be $sg_a$). For example $|1 se |2 = {+1, -1}$: you must pull $|2$ back by $1$, and either other sign does it. With *different* signs there is only one answer: $+3 se -2 = +5$. #lean("se_same_lt", "se_diff") And $0 se b$ also has two answers (the next section).]

// =================================================================

= Combination and separation

== Combination

We define binary combination, written $a cm b$, like so:
$
a cm b := \ cases(
  (sg_a,m_a+m_b) & if1 sg_a = sg_b\, "otherwise",
  (sg_a,m_a-m_b) & if1 m_a gt.eq m_b,
  (sg_b,m_b-m_a) & if1 m_a < m_b,
)
$

The identity element of binary combination $iden(cm)$ is equal to $0$.

An advantage that combination has is that it is fully commutative, i.e. $a cm b = b cm a$ for all $a,b$.

#figure(
  doodle(size: 250, unit: 15, reach: 7, pts: (
    (armxy(0, 5), $+5$, COL.at(0)), (armxy(2, 7), $|7$, COL.at(2)), (armxy(2, 2), $|2 = +5 cm |7$, black),
  ), segs: (((0, 0), armxy(0, 5), 3pt + COL.at(0).lighten(40%)), ((0, 0), armxy(2, 7), 3pt + COL.at(2).lighten(40%)))),
  caption: [The tug of war: $+5$ and $|7$ pull against each other, and $|$ wins by $2$.],
)

#works[The definition, including $0$: since $0$ has no sign, it differs from every sign, so $0 cm b$ falls in the last line and gives $b$. #lean("cm") The identity is $0$, and in fact *one example is enough*: if $a cm e = a$ for a single $a eq.not 0$, then $e = 0$. #lean("zero_isIdentity", "cm_eq_self", "zero_cm", "cm_zero") Commutative: #lean("cm_comm").

A small layout suggestion: "if $sg_a = sg_b$, otherwise" on the first line reads as though "otherwise" belongs to that line. Writing the last two lines as "if $sg_a eq.not sg_b$ and $m_a gt.eq m_b$" and "if $sg_a eq.not sg_b$ and $m_a < m_b$" says the same thing more plainly.]

#proposal[Say what combination does *not* do: *brackets matter*.
$
(+1 cm |1) cm -1 = 0 cm -1 = -1, quad quad +1 cm (|1 cm -1) = +1 cm 0 = +1.
$
#lean("cm_not_assoc", "cm_assoc_same_sign") The cause: $+1$ is cancelled by *both* $|1$ and $-1$, so whichever pair you combine first cancels and the third is left standing. (On one axis brackets don't matter.) This one fact is why there is no triaxial exponential (Section 7).]

== Separation

Combination has an inverse, named separation, written $a se b$, defined like so:

$
a se b := \ cases(
  (sg_a,m_a+m_b) & if1 sg_a eq.not sg_b\, "otherwise",
  (sg_a,m_a-m_b) & if1 m_a gt.eq m_b,
  (ns_b,m_b-m_a) & if1  m_a < m_b,
)\
$

Separation has a right identity, $0$, but no left identity.

#fix[*The case $a = 0$ is missing.* Take $0 se |2$. The sign of $0$ is $emptyset$, which differs from $|$, so the first line fires and gives "$(emptyset, 2)$": a size-2 number with no sign, which isn't a number at all. The right answer is *the two opposites* of $|2$: $0 se |2 = {+2, -2}$, because $|2 cm +2 = 0$ and $|2 cm -2 = 0$. #lean("se_zero_left", "two_opposites")

The other cases are all correct: #lean("se", "se_zero_right", "se_diff", "se_same_gt", "se_self", "se_same_lt") (and $b = 0$ happens to work already, giving $a$).]

#proposal[Put the zero cases first, so nothing depends on $emptyset$ "differing from" a sign:
$
a se b := cases(
  a & if1 b = 0,
  (ns_b, m_b) & if1 a = 0 "and" b eq.not 0,
  (sg_a, m_a + m_b) & if1 sg_a eq.not sg_b,
  (sg_a, m_a - m_b) & if1 sg_a = sg_b "and" m_a gt.eq m_b,
  (ns_b, m_b - m_a) & if1 sg_a = sg_b "and" m_a < m_b,
)
$
Then: *separation always has one or two answers, never zero and never three.* #lean("se_nonempty", "se_ncard_le_two")]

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
  caption: [Left: two different numbers pull $|2$ back to $|1$. Right: for $b = |2$, every $a$ on the orange stretch (from $0$ up to, but not including, $|2$ itself) has *two* answers; every other $a$ has one.],
)

#aside[*Why not just pick one opposite and call it "the negative"?* We'd want the negative of the negative to be the number itself. But the opposites of $+1$ are $-1$ and $|1$; pick one; its opposites are $+1$ and the third; and so on round the triangle. Pairing off three things two by two is impossible, so some number's chosen opposite's opposite is not itself.]

// =================================================================

= Fusion and diffusion

== Fusion

We define fusion, written $a fu b$, like so:
$
a fu b := (sg_a + sg_b, m_a times m_b)
$

The identity element of fusion $iden(fu)$ is equal to $+1$.

#aside[As an aside: adding $sg_a + sg_b$ is possible because the signs ${+,-,|}$ are isomorphic to $ZZ_3 = {0,1,2}$ as discussed earlier.]

#works[The definition, the identity, commutativity and associativity. #lean("fu", "pOne_isIdentity", "fu_comm", "fu_assoc")]
#fix[*The $0$ case.* $sg_0 = emptyset$ and "$emptyset + sg_b$" isn't defined. Add a line: $a fu b = 0$ if $a = 0$ or $b = 0$. #lean("fu_zero", "zero_fu")]

#example[$-2 fu |3$: signs $1 + 2 = 3 = 0$, so $+$; sizes $2 times 3 = 6$. Answer: $+6$. \
  $-1 fu -1$: signs $1 + 1 = 2$, so $|$. *Answer: $|1$, not $+1$.* $+1$ is the uniaxial answer; on the axes, squaring $-1$ turns it a further third of a turn, onto $|$. #lean("mOne_sq", "pOne", "mOne", "bOne")]

An advantage that fusion has is that it is fully commutative, i.e. $a fu b = b fu a$ for all $a,b$. In addition, fusion is left-distributive over combination and separation, in that:
$
a fu (b cm c) &= (a fu b) cm (a fu c)\
a fu (b se c) &= (a fu b) se (a fu c)\
$

Since fusion is commutative, we can also show that it is right-distributive over combination and separation:
$
(a cm b) fu c &= (a fu c) cm (b fu c)\
(a se b) fu c &= (a fu c) se (b fu c)\
$

Fusion is also associative, e.g. $a fu (b fu c) = (a fu b) fu c$.

#works[*This is a real theorem, and it's true*, on both sides, over combination *and* separation, including every case with $0$. #lean("fu_cm", "cm_fu", "fu_se") (For separation the two sides are sets, and they are the same set; this needs $a eq.not 0$, since fusing by $0$ squashes everything.)]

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
  caption: [Why fusion distributes: fusing by $-2$ turns the *whole picture* a third of a turn and doubles every size. Turning keeps "same axis" and "different axes" as they were; doubling keeps "which is bigger". So the tug of war comes out the same: $-6 cm +2 = -4 = -2 fu (+3 cm |1)$.],
)

We can prove fusion distributes over combination like so:
#proof[For the case where $sg_b = sg_c$,
+ $sg_a+sg_b = sg_a+sg_c$
+ $a fu (b cm c) = (sg_a, m_a) fu (sg_b,m_b+m_c)$
+ $= (sg_a+sg_b,m_a times (m_b + m_c))$
+ $(a fu b) cm (a fu c) = (sg_a+sg_b,m_a times m_b) cm (sg_a+sg_c, m_a times m_c)$
+ $= (sg_a+sg_b,(m_a times m_b) plus (m_a times m_c))$
+ $=(sg_a+sg_b,m_a times (m_b + m_c))$
+ $therefore a fu (b cm c) =(a fu b) cm (a fu c)$
]
#proof[For the case where $sg_b eq.not sg_c$ and $m_b gt.eq m_c$,
+ $a fu (b cm c) = (sg_a, m_a) fu (sg_b,m_b-m_c)$
+ $= (sg_a+sg_b,m_a times (m_b - m_c))$
+ $(a fu b) cm (a fu c) = (sg_a+sg_b,m_a times m_b) cm (sg_a+sg_c, m_a times m_c)$
+ $= (sg_a + sg_b,(m_a times m_b)-(m_a times m_c))$
+ $= (sg_a + sg_b,m_a times (m_b - m_c))$
+ $therefore a fu (b cm c) =(a fu b) cm (a fu c)$
]
#proof[For the case where $sg_b eq.not sg_c$ and $m_b lt m_c$,
+ $a fu (b cm c) = (sg_a, m_a) fu (sg_c, m_c - m_b)$
+ $= (sg_a + sg_c, m_a times (m_c - m_b))$
+ $(a fu b) cm (a fu c) = (sg_a+sg_b,m_a times m_b) cm (sg_a+sg_c, m_a times m_c)$
+ $= (sg_a + sg_c,(m_a times m_c)-(m_a times m_b))$
+ $= (sg_a + sg_c,m_a times (m_c - m_b))$
+ $therefore a fu (b cm c) =(a fu b) cm (a fu c)$
]

#fix[*Small slips, already mended in the text above* (so it reads correctly; here is what changed):
- the case labels said $m_a gt.eq m_b$ and $m_a < m_b$; they compare $b$ and $c$, so they should be $m_b gt.eq m_c$ and $m_b < m_c$;
- step 5 of the first proof was missing a closing bracket.

*Two facts are used without being said*, and a reader will want them:
- going from step 3 to step 4 needs "$sg_a + sg_b eq.not sg_a + sg_c$ when $sg_b eq.not sg_c$": adding the same turn to two different signs keeps them different;
- and "$m_a m_b gt.eq m_a m_c$ when $m_b gt.eq m_c$": multiplying by a *positive* $m_a$ keeps which is bigger.

*Missing cases:* $a = 0$ (both sides are $0$), $b = 0$ or $c = 0$ (both sides reduce to one fusion), and $m_b = m_c$ with different signs (both sides are $0$). All true, but the proof should mention them.]

We can then prove fusion distributes over separation like so:
#proof[For the case where $sg_b eq.not sg_c$,
+ $a fu (b se c) = (sg_a,m_a) fu (sg_b, m_b + m_c)$
+ $= (sg_a + sg_b, m_a times (m_b + m_c))$
+ $(a fu b) se (a fu c) = (sg_a + sg_b, m_a times m_b) se (sg_a + sg_c, m_a times m_c)$
+ $=(sg_a + sg_b,(m_a times m_b) + (m_a times m_c))$
+ $=(sg_a + sg_b, m_a times (m_b + m_c))$
+ $therefore a fu (b se c) = (a fu b) se (a fu c)$
]
#proof[For the case where $sg_b eq sg_c$ and $m_b >= m_c$,
+ $a fu (b se c) = (sg_a,m_a) fu (sg_b, m_b - m_c)$
+ $= (sg_a + sg_b, m_a times (m_b - m_c))$
+ $(a fu b) se (a fu c) = (sg_a + sg_b, m_a times m_b) se (sg_a + sg_c, m_a times m_c)$
+ $=(sg_a + sg_b,(m_a times m_b) - (m_a times m_c))$
+ $=(sg_a + sg_b, m_a times (m_b - m_c))$
+ $therefore a fu (b se c) = (a fu b) se (a fu c)$
]
#proof[For the case where $sg_b eq sg_c$ and $m_b < m_c$,
+ $a fu (b se c) = (sg_a, m_a) fu (ns_c,m_c-m_b)$
+ $= (sg_a+ns_c,m_a times (m_c-m_b))$
+ $(a fu b) se (a fu c) = (sg_a + sg_b, m_a times m_b) se (sg_a + sg_c, m_a times m_c)$
+ $=(not(sg_a+sg_c), (m_a times m_c) - (m_a times m_b))$
+ $=(not(sg_a+sg_c),m_a times (m_c - m_b))$
+ $
0+not 0={1,2};  quad &1+not 0={0,2};  quad &2+not 0={0,1}\
not(0+0)={1,2}; quad &not(1+0)={0,2}; quad &not(2+0) = {0,1}\
0+not 1={0,2};  quad &1+not 1={0,1};  quad &2+not 1={1,2}\
not(0+1)={0,2}; quad &not(1+1)={0,1}; quad &not(2+1) = {1,2}\
0+not 2={0,1};  quad &1+not 2={1,2};  quad &2+not 2={0,2}\
not(0+2)={0,2}; quad &not(1+2)={0,1}; quad &not(2+2) = {1,2}\
$
+ $sg_a + ns_c=not(sg_a+sg_c)$
+ $therefore a fu (b se c) = (a fu b) se (a fu c)$
]
#aside[Fusion is commutative, so each of these proofs will hold for the case $(b cm c) fu a$ and $(b se c) fu a$.]

#works[The big table in the last proof: every one of its eighteen entries is right. A one-line reason, if you want it: adding $sg_a$ *shuffles* the three signs without merging any two, so it sends "the two signs that aren't $sg_c$" to "the two signs that aren't $sg_a + sg_c$".]

== Diffusion

Fusion has an inverse, diffusion, written $a fi b$, defined like so:

$
a fi b := (sg_a - sg_b,m_a div m_b)
$

Diffusion has a right identity, $+1$, but no left identity.

Diffusion, similarly to fusion, is right-distributive over combination and separation, in that:
$
(a cm b) fi c &= (a fi c) cm (b fi c)\
(a se b) fi c &= (a fi c) se (b fi c)\
$

#works[All of it. Diffusion undoes fusion, and it *is* fusion by the inverse, $a fi b = a fu (+1 fi b)$, so it distributes on the right for free. #lean("fi", "fi_fu", "fi_eq_fu_inv", "fi_cm", "inv", "fu_inv", "inv_unique") Otoor is also right *not* to claim left-distributivity: it fails, since $+1 fi (+1 cm +1) = +1/2$ but $(+1 fi +1) cm (+1 fi +1) = +2$. #lean("fi_not_left_distrib")]
#fix[Say $b eq.not 0$ (you can't diffuse by $0$), and add the case $0 fi b = 0$.]

== Fusion and diffusion tables

We get two tables, one for the sign of the resulting number after fusing $a fu b$ and one for the sign of the resulting number after diffusing $a fi b$.

#pair(otable($fu$, (a, b) => a + b), otable($fi$, (a, b) => a - b))

(Note that the column represents the sign of $a$ and the row represents the sign of $b$ in $a fu b$ and $a fi b$.)

These tables are identical to addition and subtraction modulo 3 respectively, like so:

#pair(
  otable($+$, (a, b) => a + b, cell: numcell, head: k => $#k$),
  otable($-$, (a, b) => a - b, cell: numcell, head: k => $#k$),
)

#works[Every entry. (These tables are now computed from the definitions rather than typed, so they can't drift.)]

// =================================================================

= Exponentiation

Now that combination, separation, fusion, and diffusion are well-defined, we can define exponentiation as so:

$
a^xvn = overbrace(a fu a fu ... fu a, n "times")\
a^b = exp(a fu ln b)\
a fu ln b=(sg_a+sg_(ln b),m_a times m_(ln b)) \
exp(x) = sum_(xvn=0)^(xp infinity) (x^xvn)/xvn!\
+2^(-3) = exp(+2 fu ln (-3)) = exp((sg_(ln(-3)),2 times m_(ln(-3)))) \
ln(a) = c iff exp(c) = a
$

Here is a table showcasing the results of exponentiation for positive exponents:

#align(center, table(
  columns: (80pt,) * 5, rows: (40pt,) * 4, align: center + horizon,
  [], [$a^0$], [$a^(+3k-2)$], [$a^(+3k-1)$], [$a^(+3k)$],
  ..range(3).map(s => ([$#signs.at(s) a$], signcell(0)) + (1, 2, 3).map(n => signcell(mod3(n * s)))).flatten(),
))

(Note that $k$ refers to any positive integer.)

#works[*The first line, and the table.* A power is repeated fusion, and every entry of the table is right. #lean("zpow", "zpow_succ", "zpow_one", "zpow_sign_add_three") In fact $k$ can be *any* integer, including $0$ and negatives: the sign only depends on the remainder of $n$ on division by $3$.]

#fix[*The line $a^b = exp(a fu ln b)$ can't work as it stands.* Three separate problems, from smallest to deepest:

+ *The letters are swapped.* In ordinary arithmetic $a^b = exp(b ln a)$. As written, $2^3 = exp(2 ln 3) = 9$, not $8$, which disagrees with the first line. ($+2^(-3)$ is also ambiguous: it could mean $(+2)^(-3)$ or $+(2^(-3))$.)
+ *A triaxial $ln$ can't remember the sign.* Suppose $ln$ turns fusion into combination, as it should. Then $ln(-2) = ln(+2) = ln(|2)$. #lean("log_forgets_sign") So $exp(b fu ln a)$ would give the same answer for $a = -2$ and $a = +2$. The proof is short (see the picture below).
+ *The series needs brackets that don't matter.* $sum x^n / n!$ adds infinitely many terms, and with $cm$ the answer depends on the order you combine them. Worse: *no* rule at all can turn combination into fusion, except the useless one that sends everything to $+1$. #lean("no_exponential") Section 7 explains why.]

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

#proposal[*What does work*, all on the axes. Three steps, each a small change.

*Step 1: whole-number powers.* Keep Otoor's first line, and add the cases for $0$ and negative $n$:
$
a^0 = +1, quad a^(n+1) = a^n fu a, quad a^(-n) = +1 fi a^n.
$
Then $a^n = (n sg_a, m_a^n)$: *multiply the sign by $n$ (mod 3), raise the size to the $n$*. The usual laws hold:
$
a^(p+q) = a^p fu a^q, quad a^(p q) = (a^p)^q, quad (a fu b)^n = a^n fu b^n.
$
#lean("zpow_zero", "zpow_add", "zpow_neg", "zpow_mul", "fu_zpow")]

#example[*$(-2)^5$, two ways.*
  + By the rule: sign $5 times 1 = 5 = 2$ (mod 3), so $|$; size $2^5 = 32$. Answer: $|32$.
  + By repeated fusion: $-2$, then $|4$, then $+8$, then $-16$, then $|32$. ✓
]
#example[*$(|3)^(-2)$.* Sign $-2 times 2 = -4 = 2$ (mod 3), so $|$; size $3^(-2) = 1/9$. Answer: $|1/9$. Check: $(|3)^2 = -9$, and $+1 fi -9 = (0 - 1, 1/9) = |1/9$. ✓]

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

#proposal[*Step 2: a logarithm that keeps the sign.* Don't make $ln a$ a triaxial number; keep the sign *beside* it:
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
    place(top + left, dx: X(0) - 18pt, dy: Y(2) + 12pt, text(size: 10pt, fill: luma(100))[size 1])
    let dot(k, x, lab) = {
      place(top + left, dx: X(x) - 4pt, dy: Y(k) - 4pt, circle(radius: 4pt, fill: COL.at(k)))
      place(top + left, dx: X(x) - 10pt, dy: Y(k) - 21pt, text(size: 11pt, fill: COL.at(k), lab))
    }
    dot(1, calc.ln(2), $-2$)
    dot(2, calc.ln(3), $|3$)
    dot(0, calc.ln(6), $+6$)
  }),
  caption: [$log$ unrolls the three axes into three parallel lines, one per sign, with each number placed at $ln$ of its size. To fuse $-2 fu |3$: *add the positions* ($ln 2 + ln 3 = ln 6$) and *add the line numbers* ($1 + 2 = 0$, back to the $+$ line). Answer: $+6$.],
)

#proposal[*Step 3: exponents are pairs.* Since $log$ turns powers into multiplying, an exponent should multiply *both* parts of the log, and the two parts can be multiplied by *different* things:
$
a^((k, x)) := (k sg_a, m_a^x), quad k in ZZ_3, quad x in RR.
$
A whole number $n$ is the pair $(n mod 3, n)$, so this includes Step 1. The laws still hold, and *every value stays on an axis*. #lean("epow", "zpow_eq_epow", "epow_add", "epow_mul", "fu_epow")]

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
      [$(0, 1)$], [keeps the size, forgets the sign], [$+2$],
      [$(2, 1)$], [the mirror: swaps $-$ and $|$], [$|2$],
      [$(2, -1)$], [the inverse], [$|1/2$],
      [$(2, 1/2)$], [the square root], [$|sqrt(2)$],
      [$(2, 2)$], [squaring (the whole number $2$)], [$|4$],
    )),
  ),
  caption: [Some exponent pairs applied to $-2$. Each is a different operation, and all of them stay on the axes. #lean("epow_size", "mirror", "mirror_eq_epow", "inv_eq_epow", "sqrt_eq_epow")],
)

#aside[*So what about fractional powers?* With pairs they are fine and stay on the axes. "$1/2$" is the pair $(2, 1/2)$: multiplying it by $2 = (2, 2)$ gives $(4, 1) = (1, 1)$, which is $1$. That's the square root, and it is *unique*: $-2$ has exactly one square root, $|sqrt(2)$, because squaring never sends two signs to the same place (BravoReturns's "no repeated signs after squaring"). #lean("sqrt", "sqrt_sq", "sqrt_unique")

But "$1/3$" has *no* pair: $3 = (0, 3)$, and $(0, 3)$ times anything has first part $0$, never $1$. A whole number $n$ can be divided by exactly when $3$ doesn't divide it. #lean("exponent_unit_iff") That is the exponent-side view of "cubes are always positive": $-1$ and $|1$ have no cube roots on the axes. #lean("no_cube_root") And a single real number can't serve as an exponent off the $+$ axis at all. #lean("no_real_exponential") Section 6 is what happens when you insist on cube roots anyway.]

#openq[*Pleccative exponents.* What is $a^(|1)$? Two walls stand in the way. No rule with $a^(x cm y) = a^x fu a^y$ exists (Section 7). And any power that respects fusion keeps positive numbers positive, with three signs or any finite tower of $eta$s (Section 7), so $2^(|1)$ can't be a turned $2$ on the axes. Section 10 shows where it goes instead.]

// =================================================================

= $eta$ and $mu$: the triaxial imaginaries

BravoReturns started this on the Discord (05/12/2026):

#block(inset: (left: 14pt), stroke: (left: 1.5pt + luma(170)), text(size: 14pt)[
_Squares are invertible in pleccative because $++ = +$, $-- = |$, $|| = -$. There are no repeated signs after squaring, meaning no square root can have two different signs. Thus $a^2 = b^2$ means $a = b$. However, cube roots are not invertible because $+++ = +$, $--- = +$, $||| = +$. They all turn into positives, meaning a cube root could have been any sign. Thus $a^3 = b^3$ means $a = {+b, -b, |b}$. The only sign that maintains its original self when cubed is $+$, so $root(3, +1) = +1$. However, the other two aren't so lucky, becoming imaginary: $root(3, -1) = eta$, $root(3, |1) = mu$. This also means $eta^3 = -1$, $mu^3 = |1$, $eta^6 = (eta^3)^2 = (-1)^2 = |1$. Therefore $eta^6 = mu^3$._])

#works[*Every step.* Squaring is a shuffle, cubing is a collapse. #lean("sqrt_unique", "cube_sign", "no_cube_root") And this is *exactly* how $i$ was invented: on the real line every square is positive, so $sqrt(-1)$ needed a new number. On the axes every cube is positive, so $root(3, -1)$ needs a new number. $eta$ is to the triaxial numbers what $i$ is to the uniaxial ones.]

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
Signs still *add mod 3*, sizes multiply as before: $eta fu eta = (1/3 + 1/3, 1 times 1) = (2/3, 1) = mu$. (Multiplying every sign by $3$ gives whole numbers mod $9$ instead, which is how the Lean file counts them: same arithmetic, other units.) Here is every sign's square, cube, fourth, sixth and ninth power (*read across*):

#{
  let ps = (1, 2, 3, 4, 6, 9)
  align(center, text(size: 13pt, table(
    columns: (44pt,) * (ps.len()), rows: 26pt, align: center + horizon,
    ..ps.map(p => if p == 1 { [$x$] } else { [$x^#p$] }),
    ..range(9).map(k => ps.map(p => ninecell(p * k))).flatten(),
  )))
} #lean("Sign9", "toNine", "toNine_add", "eta", "mu")

#works[Reading off the $eta$ row: $eta^2 = mu$, $eta^3 = -1$, $eta^4 = -eta$, $eta^6 = |1 = mu^3$. All as BravoReturns and luna said. #lean("eta_cube", "mu_cube", "mu_eq_eta_sq", "eta_four", "eta_five", "eta_six") (Here $-eta$ means $-1 fu eta$: $eta$ turned a further third of a turn.) And $eta^9 = +1$, with no smaller power doing it. #lean("eta_order")]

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

#openq[*Is that the end?* No: $eta$ itself has no cube root among the nine signs, #lean("eta_no_cube_root") so adding one needs signs in *ninths* ($27$ signs), then $27$ths ($81$ signs), and so on: in the limit every fraction with a power of $3$ on the bottom is a sign, and they fill the circle densely (squares stay fine all the way #lean("nine_sq_inj")). In the limit the turns *are* the circle, and that is where $pi$ appears (Section 10).

*How does combination work on nine axes?* Nobody has decided yet. The simplest rule is Otoor's, unchanged: same axis, sizes add; different axes, the bigger wins. Fusion would still distribute over it (the proof only uses "turning keeps same and different"). But then $eta$ cancels $+1$, which may or may not be what we want. The other option on the Discord, $CC_p = {a + b eta + c eta^2 | a, b, c in PP}$, keeps sums of different directions as new points *off* the axes: that is a planar construction, like the Plane, and gives up the "everything on an axis" spirit.]

// =================================================================

= The category-theory view

#aside[This section is *proposals and explanations*, but every claim marked ✓ is proved. Category theory only asks one question: *which maps respect which operations?* Such a map is an *arrow*; an arrow with an arrow back is an *isomorphism* (the same thing in different clothes), and one from a structure to itself is a *symmetry*. A *group* is a structure whose operation has brackets that don't matter, an identity and inverses.]

== Fusion is a group, and log is an isomorphism

$(T^*, fu)$ is a group, and $log$ is an isomorphism from it to $(ZZ_3 times RR, +)$: pairs added part by part. #lean("lg_fu", "lg_inj", "lg_surj") So *the nonzero triaxial numbers under fusion are just "three turns times the real line"*, which is the picture with three parallel lines in Section 5.

== Fusion is a symmetry of combination

Distributivity says more than it seems. For a fixed $a eq.not 0$, the map "fuse by $a$" respects combination, and it can be undone (fuse by $a$'s inverse). So it is an *automorphism of $(T, cm)$*: a symmetry of the tug of war. #lean("fu_cm", "inv_fu_fu") The square says the same in a picture: going right-then-down equals going down-then-right.

#csquare($(b, c)$, $b cm c$, $(a fu b, a fu c)$, $a fu (b cm c)$, $cm$, $a fu$, $a fu$, $cm$)

The *mirror* (swap $-$ and $|$) is another symmetry, of combination *and* of fusion. #lean("mirror_cm", "mirror_fu") Turning (three ways) and mirroring (two ways) together move the three axes in every one of their $6$ possible arrangements, and scaling stretches sizes. These are the symmetries of the tug of war.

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

- turns to turns: multiply by some $k in ZZ_3$;
- sizes to sizes (continuous ones): multiply by some $x in RR$;
- turns to sizes: only $0$, because $3 v = 0$ forces $v = 0$;
- *sizes to turns: only $0$*, with no continuity needed: $x = 3 dot (x slash 3)$, and three times any turn is $+$. The same holds for $9$ signs, $27$, any finite number. #lean("no_size_to_sign")

So *the continuous power maps are exactly the pairs $(k, x)$* of Section 5 (the second piece is standard, not yet in Lean), and *every power map keeps positive numbers positive*. #lean("power_keeps_positive") The pairs form a number system $ZZ_3 times RR$, added and multiplied part by part; a whole number $n$ sits inside as $(n mod 3, n)$, and can be divided by exactly when $3 divides.not n$. #lean("exponent_unit_iff") Its first part is the field $FF_3$: *fusion adds signs, powers multiply them*, and $(a fu b)^n = a^n fu b^n$ is just $n(sg_a + sg_b) = n sg_a + n sg_b$.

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

// =================================================================

= Patterns in the tables

NOTE: this stuff should be quarantined. This is too scary for the general public. BE WARNED.

This is observed when adding the values of each corresponding cell of the fusion and diffusion tables:

#pair(grid3((a, b) => 2 * a, cell: numcell), grid3((a, b) => 2 * a))

And similarly when subtracting the values of the fusion table from the diffusion table:

#pair(grid3((a, b) => 2 * b, cell: numcell), grid3((a, b) => 2 * b))

What does this mean? I have no fucking clue. But it's AWESOME.

Let's try to add and subtract these two tables:

#pair(
  grid3((a, b) => 2 * (a + b), cell: numcell), grid3((a, b) => 2 * (a + b)),
  grid3((a, b) => 2 * (a - b), cell: numcell), grid3((a, b) => 2 * (a - b)),
)

NOTE: this stuff should be quarantined. This is too scary for the general public. BE WARNED.

#works[*Every table is right* (all computed here). One wording slip: the second pair is the *fusion table minus the diffusion table*, $F - D$, not the other way round. #lean("table_add", "table_sub")]

#proposal[*What it means: they're all squares.* Write $F = a + b$ (fusion) and $D = a - b$ (diffusion), with $a$ the column. Adding tables is fusing the results, so:
- $F + D = 2a$ is the sign of $(a fu b) fu (a fi b) = a fu a = a^2$: it depends only on the column;
- $F - D = 2b$ is the sign of $(a fu b) fi (a fi b) = b^2$: it depends only on the row;
- $2a + 2b = 2F$ is the sign of $(a fu b)^2$, and $2a - 2b = 2D$ is the sign of $(a fi b)^2$.
So the quarantined tables are the *squaring* tables, and since squaring swaps $-$ and $|$, each looks like the fusion or diffusion table in a mirror. Nothing scary: it is $(a fu b)^2 = a^2 fu b^2$.]

== Taking the tables further

#aside[*Leon's tables.* The ideas in this part, adding tables to themselves, multiples of the fusion table, the power table added to itself and walked down the $eta$ tower, are Leon's; the review checked them and wrote them up.]

*Multiples of the fusion table are power tables.* Adding $F$ to itself $n$ times gives $n F$, the sign table of $(a fu b)^n$. After three it repeats:

#align(center, grid(columns: 5, column-gutter: 1em,
  ..range(5).map(n => labelled[$#n F$: $(a fu b)^#n$][#grid3((a, b) => n * (a + b), cs: 24pt)]),
))

*Adding the power table to itself.* Otoor's exponentiation table, as a table: row $sg_a$, column $n$ (mod 3), entry the sign of $a^n$, which is $n sg_a$. Adding a table to itself fuses each entry with itself, so $k$ copies give the sign of $(a^n)^k = a^(k n)$: #lean("table_pow_add")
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

Look who turns up: $T_2 = F + D$ and $T_7 = F - D$ are *Otoor's two quarantined tables*. The Fibonacci sequence of tables walks through both. This works for *any* two starting tables: four Fibonacci steps multiply everything by $2$, which swaps $-$ and $|$. #lean("tstep", "fib_tables_mirror") With nine signs it takes twelve steps to reach the mirror and twenty-four to come back. #lean("fib_tables_mirror_nine") (These are the Fibonacci numbers mod 3 and mod 9: $0, 1, 1, 2, 0, 2, 2, 1, 0, dots$, with $F_4 = 3$ and $F_5 = 5 equiv 2$. Section 9 does Fibonacci with sizes.)

*Pascal's triangle by fusion.* Put a number $a$ at the top, $+1$ outside, and let each cell be the fusion of the two above. Every cell is a power of the top: row $n$, place $k$ holds $a^binom(n, k)$. #lean("fpas", "fpas_eq_zpow") With $a = -2$ the sizes are $2^binom(n, k)$ and the signs are Pascal's triangle mod 3, a *three-coloured Sierpiński triangle*:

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

*Where brackets matter, exactly.* Combine three unit numbers both ways round. Out of all $27$ choices of signs, the brackets matter in exactly $6$: *when all three arms pull at once*. #lean("unit_assoc_iff", "unit_same", "unit_diff", "two_one") With sizes too, the brackets can matter whenever three different signs meet.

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

*Fusion plus power is a shifted power.* Add the fusion table ($a + b$) to the power table ($a b$) cell by cell, then turn every entry by one more $-$ (sign $1$): $(a + b) + a b + 1 = (a + 1)(b + 1)$. So "fuse, then add the power, then turn by $-$" is the power table *with both labels moved on by one*. #lean("table_fu_pow")

*Turning a table over.* The fusion table is its own transpose; turning the diffusion table over gives its *mirror* ($b - a = 2(a - b)$). #lean("table_transpose") And there are $3^9 = 19683$ sign tables in all, every one of them a *polynomial* in $a$ and $b$: for example, the "same sign?" table is $1 - (a - b)^2$. #lean("table_same_poly")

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

// =================================================================

= The famous constants on the axes: $phi$, Fibonacci and the plastic number <constants>

#let PHI = (1 + calc.sqrt(5)) / 2
#let RHO = 1.3247179572
#let KAP = 0.6823278038
#let fibs(N) = { let f = (0, 1); for i in range(N) { f.push(f.at(-1) + f.at(-2)) }; f }
// a sequence of tug-of-war numbers drawn on the axes, joined in order
#let walk(xs, scale, col, size: 200, unit: 70, reach: 1, labels: 3, maxr: 1.25) = {
  let shown = xs.filter(x => x != none and x.at(1) <= maxr)
  let P(x) = armxy(x.at(0), x.at(1) * scale)
  doodle(size: size, unit: unit, reach: reach,
    segs: range(shown.len() - 1).map(i => (P(shown.at(i)), P(shown.at(i + 1)), 0.9pt + col)),
    pts: shown.enumerate().map(((i, x)) => (P(x), if i < labels { $x_#i$ } else { [] }, COL.at(x.at(0)))))
}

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
#lean("gold_cm_psi", "gold_fu_psi") What they lose is the equation itself: neither $psi$ solves $x^2 = x cm +1$, so on the axes it has one root, not two (figure in Section 9.4). #lean("psi_not_golden")

== Fibonacci by combination

Fibonacci's rule is "add the last two". On the axes, *combine* the last two:
$
x_(n+2) = x_(n+1) cm x_n.
$
Start with $+1, +1$ and nothing ever pulls the other way: $+1, +1, +2, +3, +5, +8, dots$ The Fibonacci numbers live on every ray (start with $-1, -1$ for the $-$ ray). #lean("cfib", "cfib_one_one") And the powers of $phi$ obey the rule exactly, for the reason the real ones do: multiply $phi^2 = phi cm 1$ through by $phi^n$, which is allowed because *fusion distributes over combination* (Section 4). #lean("geom_of_root")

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
#lean("binet_axes") When $n$ is even, $psi_n$ is on the $+$ ray and separation subtracts; when $n$ is odd, $psi_n$ is on the other ray and separation *adds* (Section 3: different signs, sizes add). That is precisely the $-(-)$ in the real formula, done by the tug of war:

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

#proposal[*Why $psi_n$ and not $psi^n$.* On the real line $psi_n$ _is_ the power $psi^n$: it alternates because $(-1)^2 = +1$. On the axes, powers of $-1 slash phi$ turn *a third of a turn* each time ($-1 fu -1 = |1$), visiting all three rays, so they are not the balanced sequence. The real line's two-step alternation has no fusion power behind it on the axes. This is the same clash as everywhere in this document: *Fibonacci is a two-armed story*. The axes' own version should be built from cubes, and it is.]

== Cubes instead of squares: the plastic number

On the real line, *squaring* forgets the sign, so the golden equation $x^2 = x + 1$ has one root on each of the two sides. On the axes it is *cubing* that forgets the sign (Section 6). So the triaxial golden equation is
$
x^3 = x cm +1.
$
And it has *exactly one root on each ray*:
- on $+$: $rho^3 = rho + 1$, $rho approx #num(RHO)$, the *plastic number*;
- on $-$ and on $|$: the size $kappa approx #num(KAP)$ with $kappa^3 = 1 - kappa$, giving $-kappa$ and $|kappa$.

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

#openq[*Is there a triaxial Binet formula for Padovan?* On the real line, the Padovan numbers are $a rho^n + b alpha^n + overline(b) overline(alpha)^n$, where $alpha, overline(alpha)$ are the other two roots of $x^3 = x + 1$; but those are *complex* (size $approx 0.869$), off the axes. On the axes the other roots are $-kappa$ and $|kappa$ instead. Can the Padovan numbers be built from $rho^n$, $(-kappa)^n$ and $(|kappa)^n$ with $cm$ and $se$? (Combination isn't associative, so the order of combining would matter.)]

// =================================================================

= Leaving the axes: $pi$, $phi$ and Euler

#aside[*This section is planar*: it leaves the axes on purpose, to answer the community's questions about $pi$, Euler and $2^(|1)$. Nothing earlier depends on it. The facts about turning, $phi$, $cos$ and the nonagon are in Lean; the matrix exponentials are computed, not proved. The plan is to split the planar research off into its own document.]

== Euler's identity is already on the axes

$e^(i pi) = -1$ says that half a turn is a number; it needs $pi$ only because a half turn is measured round a circle. On the axes *a third of a turn is already a number*, $-1$, with $-1 fu -1 fu -1 = +1$: the axes come with their own $e^(2 pi i slash 3)$ built in. And $e^(i pi) + 1 = 0$, "the two square roots of $1$ cancel", has the triaxial version *the three cube roots of $+1$ cancel*: $+1$, $-1$ and $|1$, counted together as a flat sum, make $0$. (With brackets it depends on the order, $(+1 cm -1) cm |1 = |1$. The flat sum is the $(0, 0, 0)$ on the Discord's 3D graphs.)

== Sizes into turns: where $pi$ comes in, and what $2^(|1)$ is

The open question at the end of Section 5 has an answer, and $eta$ and $mu$ are part of it.

*On the axes: no.* For $2^(|1)$ to be a turned $2$, the exponent would have to turn a *size* ($ln 2$) into a *turn*. Section 7 proves that's impossible with three signs, and with nine, or $27$, or any finite level of the $eta$ tower: $x = N dot (x slash N)$, and $N$ times any sign is $+$. #lean("no_size_to_sign", "power_keeps_positive") So *every power of a positive number is positive*, however many $eta$s we add.

*On the circle: yes.* Once the turns form a whole circle, a size can become a turn: that is exactly what $e^(i theta)$ does, and it is the first place $pi$ is needed (half a turn is $pi$, not $0$). #lean("circle_turns") So *$pi$ appears exactly when sizes are allowed to become turns*. In the plane, BravoReturns's $2^(|1) = e^((ln 2) P)$ is
$
2^(|1) = 1 / sqrt(2) "turned" 34.4 degree "towards" |, quad "about" 29% "of the way to the" | "axis".
$

*With $eta$: approximately, never exactly.* Each level of the tower has a nearest sign to that direction. The nine signs already do well: the nearest is $|mu$ (sign $8 slash 3$, i.e. $-1 slash 3$), $5.6 degree$ away. The angle is $(sqrt(3) ln 2) slash (4 pi)$ of a turn, which by the Gelfond–Schneider theorem is not a fraction, so *no level of the tower ever hits it*; each level gets closer:

#grid(columns: (1fr, auto), align: horizon, column-gutter: 1em,
  text(size: 13pt, table(columns: 3, inset: 5pt, align: center,
    table.header([*signs*], [*nearest sign*], [*off by*]),
    [$3$], [$0$ ($+$)], [$34.4 degree$],
    [$9$], [$-1 slash 3$ ($|mu$)], [$5.6 degree$],
    [$27$], [$-3 slash 9 = -1 slash 3$], [$5.6 degree$],
    [$81$], [$-8 slash 27$], [$1.16 degree$],
    [$243$], [$-23 slash 81$], [$0.32 degree$],
    [$729$], [$-70 slash 243$], [$0.17 degree$],
  )),
  box(width: 200pt, height: 200pt, {
    place(top + left, rays(9, size: 200, len: 70, col: k => if k == 8 { ninecol(k) } else if calc.rem(k, 3) == 0 { COL.at(calc.quo(k, 3)) } else { luma(200) }, lab: k => if calc.rem(k, 3) == 0 or k == 8 { ninename.at(k) } else { [] }, thick: k => if calc.rem(k, 3) == 0 { 1.8pt } else { 0.8pt }))
    let a = 30deg - 34.394deg
    let r = 70 / calc.sqrt(2)
    place(top + left, line(start: (100pt, 100pt), end: ((100 + r * calc.cos(a)) * 1pt, (100 - r * calc.sin(a)) * 1pt), stroke: (paint: black, dash: "dashed", thickness: 1pt)))
    place(top + left, dx: (100 + r * calc.cos(a)) * 1pt - 4pt, dy: (100 - r * calc.sin(a)) * 1pt - 4pt, circle(radius: 4pt, fill: black))
    place(top + left, dx: (100 + r * calc.cos(a)) * 1pt - 4pt, dy: (100 - r * calc.sin(a)) * 1pt + 6pt, text(size: 12pt)[$2^(|1)$])
  }),
)

So the answer to the community's question: *$eta$ and $mu$ point $2^(|1)$ in roughly the right direction, but only the full circle holds it, and the full circle is where $pi$ lives.* (Its size is exactly $1 slash sqrt(2)$: proved in `Exponent.lean`.)

== Euler's formula needs the plane

Euler's *formula* $e^(i theta) = cos theta + i sin theta$ comes from a series, and a series needs an addition where brackets don't matter: the plane, not the axes. BravoReturns did exactly this with $3 times 3$ matrices: $P$ moves each axis to the next, $P^3 = I$, and
$
e^(x P) = F_0(x) I + F_1(x) P + F_2(x) P^2, quad F_k (x) = sum_(n equiv k space (mod 3)) x^n / n!.
$
At $x = ln 2$ this is $2^(|1) approx #num(Fk(0, L2), d: 5) I + #num(Fk(1, L2), d: 5) P + #num(Fk(2, L2), d: 5) P^2$. The three coefficients add up to exactly $2$, and they obey a *cubic* Pythagoras, $F_0^3 + F_1^3 + F_2^3 - 3 F_0 F_1 F_2 = 1$ (here #num(calc.pow(Fk(0, L2), 3) + calc.pow(Fk(1, L2), 3) + calc.pow(Fk(2, L2), 3) - 3 * Fk(0, L2) * Fk(1, L2) * Fk(2, L2), d: 10)), the three-armed cousin of $cos^2 + sin^2 = 1$.

#figure(
  stack(spacing: 6pt,
    plot(((x => Fk(0, x), COL.at(0)), (x => Fk(1, x), COL.at(1)), (x => Fk(2, x), COL.at(2))), -3, 2.1, -3.2, 3.4),
    text(size: 12pt)[#text(fill: COL.at(0))[$F_0$] #h(1em) #text(fill: COL.at(1))[$F_1$] #h(1em) #text(fill: COL.at(2))[$F_2$]]),
  caption: [The three parts of $e^(x P)$: they play the roles of $cos$ and $sin$, and their derivatives cycle like them ($F'_0 = F_2$, $F'_1 = F_0$, $F'_2 = F_1$).],
)

*The triaxial Euler formula, with $pi$.* Let $K = (P - P^2) slash sqrt(3)$. Then
$
e^((2 pi slash 3) K) = P, quad quad e^(2 pi K) = I.
$
In words: *a third of a turn is the exponential of $2pi/3$ times $K$*, just as $e^(i theta)$ turns by $theta$; and a whole turn is the exponential of $2 pi$. (Checked numerically to 12 decimal places.) $K$ is the triaxial $i$ of the plane: in the complex picture, $K$ becomes exactly $i$.

== Euler from the Fibonacci side

Binet's formula and Euler's formula are *the same machine*. Put them side by side:
$
F_n = (phi^n - psi^n) / (phi - psi), quad quad quad (sin n theta) / (sin theta) = (z^n - overline(z)^n) / (z - overline(z)), quad z = e^(i theta).
$
Both say: a two-step rule has two *geometric* solutions; subtract them and divide by the gap. The rules are
#align(center, text(size: 14pt, table(
  columns: 4, align: center + horizon, inset: 6pt,
  table.header([], [*rule*], [*its two roots*], [*roots multiply to*]),
  [Fibonacci], [$x_(n+2) = x_(n+1) + x_n$], [$phi, psi$: on the line], [$-1$],
  [turning by $theta$], [$x_(n+2) = 2 cos theta dot x_(n+1) - x_n$], [$e^(plus.minus i theta)$: on the circle], [$+1$],
)))
The only difference is that one sign, $-1$ against $+1$, and $i$ converts one into the other: $F_n = i^(n-1) U_(n-1)(-i slash 2)$, where $U_(n-1)(cos theta) = sin n theta slash sin theta$. *Fibonacci is Euler's sine at an imaginary angle.* (Check: $n = 3$ gives $i^2 dot (-2) = 2 = F_3$.)

*Where $phi$ meets $pi$.* The golden ratio is the pentagon's number:
$
phi = 2 cos (pi / 5) = e^(i pi slash 5) + e^(-i pi slash 5).
$
#lean("gold_eq_two_cos") Every number $2 cos theta$ has a partner, $2 cos 2 theta = (2 cos theta)^2 - 2$: *the doubling map* $T(x) = x^2 - 2$. On the golden pair it is a swap, $phi - 1 arrow.r.long.bar -phi arrow.r.long.bar phi - 1$: two arms, like the two signs of the real line. #lean("gold_double")

*The three-armed version is the nonagon.* Take ninths of a turn (signs in thirds, the directions of $eta$ from Section 6), and the numbers $theta_k = 2 cos(2 pi k slash 9)$. Then doubling *cycles three of them*:
$
theta_1 arrow.r.long.bar theta_2 arrow.r.long.bar theta_4 arrow.r.long.bar theta_8 = theta_1, quad quad theta_1 approx 1.532, quad theta_2 approx 0.347, quad theta_4 approx -1.879,
$
and they are the three roots of $x^3 - 3 x + 1 = 0$, as $phi - 1$ and $-phi$ are the two roots of $x^2 + x - 1 = 0$. #lean("nona", "nona_double", "nona_cycle", "nona_cubic") So where the pentagon gives a pair of numbers swapped by doubling, the nonagon gives a *triple turned* by doubling. That is the shadow of $eta$ on the real sizes: $theta_k = eta^k + eta^(-k)$ when $eta$ is drawn in the plane, and doubling walks the six ninths that aren't old axes in one cycle, $eta -> mu -> -eta -> |mu -> |eta -> -mu -> eta$.

// =================================================================

= The Lean certificate <cert>

#let cert = json("lean/OtoorsTypst.cert.json")

Every theorem cited in this document with a ✓ Lean tag is proved in `lean/OtoorsTypst.lean`, and every theorem in that file is cited here or used by one that is. The check was made by `python tools/otoors_cert.py`:

#block(stroke: 1pt + rgb("#12A150"), inset: 12pt, radius: 4pt, width: 100%, text(size: 13pt)[
  *Certificate.* File `lean/OtoorsTypst.lean` (SHA-256 #raw(cert.sha256.slice(0, 16))…), checked #cert.date with #cert.lean, Mathlib #raw(cert.mathlib.slice(0, 12)). \
  *#cert.theorems theorems and #cert.definitions definitions; #cert.errors errors, #cert.warnings warnings, #cert.sorry `sorry`.* \
  Axioms used: #cert.axioms_used.join(", ") #if cert.nonstandard_axioms.len() == 0 [(Lean's three standard axioms, nothing else)]. \
  #cert.results declarations are cited in this document; the other #cert.helpers are helpers used by their proofs.
])

#figure(
  image("lean/OtoorsTypst-map.png", width: 100%),
  caption: [The map of the Lean file. Every declaration sits on the circle, grouped by section of this document. A curve joins each one to the earlier results its proof uses (coloured) or the definitions it uses (grey). Big dots are the workhorses: combination `cm`, fusion `fu`, and the separation cases. Drawn by `tools/otoors_map.py`.],
)

Below, every declaration by section: *black* ones are cited in this document, #text(fill: luma(130))[grey] ones are helpers used by their proofs. Each one's statement in words is in the map, `lean/OtoorsTypst.md`.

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
