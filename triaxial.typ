// =====================================================================================================
//  Triaxial arithmetic: numbers with three signs.  A community paper of the |Pleccation Hub.
//
//  Every "✓ Lean" tag is proved in lean/Triaxial.lean; tools/triaxial_cert.py checks the citations both ways
//  and writes the certificate printed in Appendix A. Tables, numbers and pictures are computed from the
//  definitions when the document compiles. References: triaxial.bib. The plane has its own sketch: planar.typ.
//
//  Compile:  typst compile triaxial.typ
// =====================================================================================================

#import "triaxial-lib.typ": *

// ---------------------------------------------------------------------------------------------- page
#set document(title: "Triaxial arithmetic", author: "The |Pleccation Hub community")
#set page(paper: "a4", margin: (x: 2.4cm, top: 2.5cm, bottom: 2.6cm), numbering: "1", number-align: center)
#set text(size: 11pt, lang: "en")
#set par(justify: true, leading: 0.62em, first-line-indent: 1.2em, spacing: 0.75em)
#set enum(indent: 1em)
#set list(indent: 1em)
#set heading(numbering: "1.1")
#set footnote.entry(separator: line(length: 25%, stroke: 0.5pt))
#set table(stroke: 0.5pt + luma(150))
#show figure.caption: set text(size: 0.9em)
#show heading: set block(above: 1.5em, below: 0.8em)
#show heading.where(level: 1): set text(size: 1.25em)
#show heading.where(level: 2): set text(size: 1.05em)
#show heading.where(level: 1): it => {
  counter(figure.where(kind: "thm")).update(0)
  it
}
#show link: set text(fill: rgb("#1F4FBF"))
#show ref: set text(fill: rgb("#1F4FBF"))

// ---------------------------------------------------------------------- theorem-like environments
// One counter for theorems, lemmas, propositions, corollaries and definitions, numbered by section.
#let thm-numbering(n) = context numbering("1.1", counter(heading).get().first(), n)
#show figure.where(kind: "thm"): set block(breakable: true)
#show figure.where(kind: "thm"): it => block(width: 100%, above: 1.1em, below: 1.1em, align(left, {
  strong[#it.supplement #it.counter.display(thm-numbering)]
  if it.caption != none [ (#it.caption.body)]
  strong[.]
  h(0.4em)
  it.body
}))
// A reference to a theorem-like figure: compute its number where the figure is, not where the reference is.
#show ref: it => {
  let el = it.element
  if el != none and el.func() == figure and el.kind == "thm" {
    let loc = el.location()
    let sec = counter(heading).at(loc).first()
    let n = counter(figure.where(kind: "thm")).at(loc).first()
    link(loc, [#el.supplement #numbering("1.1", sec, n)])
  } else { it }
}
#let env(kind, body, name: none, upright: false) = figure(kind: "thm", supplement: kind, numbering: thm-numbering,
  caption: if name == none { none } else { name }, outlined: false,
  if upright { body } else { emph(body) })
#let theorem(name: none, body) = env([Theorem], body, name: name)
#let lemma(name: none, body) = env([Lemma], body, name: name)
#let proposition(name: none, body) = env([Proposition], body, name: name)
#let corollary(name: none, body) = env([Corollary], body, name: name)
#let definition(name: none, body) = env([Definition], body, name: name, upright: true)
#let remark(body) = block(width: 100%, above: 0.9em, below: 0.9em)[_Remark._ #body]
#let proof(body, of: none) = block(width: 100%, above: 0.7em, below: 1em,
  [_Proof#if of != none [ of #of]._ #body #h(1fr) $square$])
#let example(body) = block(width: 100%, inset: (left: 1em), above: 0.8em, below: 0.8em)[_Example._ #body]
#let part(num, title, blurb) = {
  pagebreak(weak: true)
  v(5em)
  align(center, block(width: 80%, {
    if num != "" { text(size: 10pt, fill: luma(120), tracking: 0.25em)[PART #num] }
    v(-0.1em)
    {
      show heading: set text(size: 20pt)
      heading(level: 1, numbering: none, outlined: true, bookmarked: true, supplement: [Part], title)
    }
    line(length: 25%, stroke: 0.6pt + luma(170))
    v(0.4em)
    text(size: 10.5pt, fill: luma(80), style: "italic", blurb)
  }))
  v(3em)
}
#show outline.entry.where(level: 1): it => if it.element.numbering == none and it.element.supplement == [Part] {
  v(0.6em); text(size: 0.8em, fill: luma(100), tracking: 0.12em, upper(it.element.body))
} else { it }
#let smash = $bar.o$   // assimilation
#let flatsum(..xs) = $[#xs.pos().join($,$)]$

// ---------------------------------------------------------------------------------------------- title
#align(center, {
  text(size: 22pt, weight: "bold")[Triaxial arithmetic]
  v(0.2em)
  text(size: 13pt)[Numbers with three signs]
  v(0.8em)
  text(size: 11pt)[The |Pleccation Hub community]
  v(0.1em)
  text(size: 9.5pt, fill: luma(90))[Edited by Leon, from work by Otoor, Ellie, BravoReturns, Olivia Maxwell, k, Mirabelle, luna, Leppy, Benhide, Choco, Onzé, Vandell, Bivec2860 and others \ December 2026 · a living document: corrections and additions are welcome]
})
#v(1em)
#block(inset: (x: 2.2em))[
  #set par(first-line-indent: 0em)
  #text(size: 10pt)[
    *Abstract.* A triaxial number is $0$ or a pair consisting of a sign in $ZZ_3$ and a positive real magnitude. We study the arithmetic of these numbers as it was developed on the |Pleccation Hub server. Addition (_combination_) is the tug of war: equal signs add their magnitudes, different signs subtract them. Multiplication (_fusion_) adds signs and multiplies magnitudes. Combination is commutative with identity $0$, every nonzero number has exactly two opposites, and we prove that $(a cm b) cm c = a cm (b cm c)$ for three numbers on different rays exactly when the middle magnitude is at least the sum of the other two. Fusion makes the nonzero numbers a group isomorphic to $ZZ_3 times RR$ and distributes over combination. The only symmetry of both operations, apart from the identity, is the _mirror_ that exchanges $-$ and $|$, an analogue of complex conjugation; so $-$ and $|$ are interchangeable, and only $+$ is special. We show that no non-constant map turns combination into a group operation, which rules out an exponential function, and that exponents are naturally pairs in $ZZ_3 times RR$. Cube roots of $-1$ require nine signs; continuing gives the Prüfer $3$-group. We describe the golden and plastic numbers on three axes, the flat exponential series, sign tables, and the effect of replacing real magnitudes by surreal ones. Most results are verified in Lean 4.
  ]
]
#v(0.5em)
#outline(depth: 1, title: [Contents]) <contents>

// =====================================================================================================
= Introduction <intro>

On the real line a nonzero number has one of two signs. The question that started the |Pleccation Hub server on 1 December 2026 was what happens with three: a number line with three arms (we call them _rays_), red $+$, blue $-$ and a new green $|$ (read "pleccative"), meeting at $0$ (@fig-tripod). This paper collects what the community has worked out, states it precisely, and proves it.

The answer depends on which rules one keeps. The system studied here keeps two: every number lies on one of the three rays, and the operations are defined directly on the rays. It gives up associativity of addition. The alternative, which places numbers in the plane between the rays and keeps associativity, is sketched separately in `planar.typ`.

#figure(
  doodle(size: 210, unit: 21, pts: (
    (armxy(0, 3), $+3$, COL.at(0)), (armxy(1, 2), $-2$, COL.at(1)), (armxy(2, 4), $|4$, COL.at(2)), ((0, 0), $0$, black),
  ), segs: (((0, 0), armxy(0, 3), 3pt + COL.at(0).lighten(50%)), ((0, 0), armxy(1, 2), 3pt + COL.at(1).lighten(50%)))),
  caption: [The tripod. The distance from $+3$ to $-2$ is $5$, because the path between two rays runs through $0$.],
) <fig-tripod>

== Summary of results

Part I develops the arithmetic of three signs.

- *Combination* (@combination) is the unique addition on the tripod that adds magnitudes along each ray and never increases distances; it equals twice the midpoint of its two arguments. It is commutative and has identity $0$, but every nonzero number has two opposites, so it cannot be associative. @thm-middle gives the exact condition for associativity, and @flat introduces the _flat sum_, which adds any number of terms without depending on their order.
- *Separation* (@separation), the inverse of combination, has one or two answers, and every answer has the same magnitude.
- *Fusion* (@fusion) adds signs and multiplies magnitudes. It is associative, has inverses, and distributes over combination; it is the only such multiplication up to symmetry. @structure describes the whole structure: $(T, cm)$ is a commutative magma with identity but not a group, and the nonzero numbers under fusion are the group $ZZ_3 times RR$. The only symmetries of both operations are the identity and the mirror.
- *Powers and logarithms* (@powers): integer powers multiply the sign by the exponent, so every cube is positive. A logarithm that keeps the sign takes values in $ZZ_3 times RR$, and exponents are pairs in the same group.
- *Two obstructions* (@walls): no non-trivial map turns combination into a group operation, so there is no exponential function of the usual kind; and with finitely many signs no additive map sends magnitudes to signs.

Part II explores further. Cube roots of $-1$ require nine signs, and the full tower of cube roots is the Prüfer $3$-group (@eta). The golden ratio and the plastic number have natural triaxial forms (@constants). The exponential series, summed flat, gives a damped three-phase wave (@flatexp). Sign tables, which record what an operation does to signs, form an arithmetic of their own (@tables).

Part III (@surreal) replaces the real magnitudes by surreal numbers and compares the result with three-player games.

== Related work

The same structure with an arbitrary number $s$ of signs, and with magnitudes from an abstract monoid, appears independently as the _multisign algebra_ of Aliaga-Rojas, Landero-Sepúlveda and Inostroza-Ponta @multisign. Their addition agrees with combination, they prove that each nonzero element has exactly $s - 1$ additive inverses, and they show that the nonzero elements under multiplication form $ZZ_s times P^times$. Their paper also discusses the PolySign numbers of von Eitzen and Golden, in which addition is associative and inverses are unique; those are the planar system of `planar.typ`.

A set of rays glued at one point is called a _hedgehog_ in topology @engelking and a _metric spider_ in probability @basrak; the distance we use is the hedgehog metric, sometimes called the British Rail metric. Surreal numbers and Hackenbush are due to Conway @onag @winningways @knuth; Cincotti extended partizan games to three players @cincotti2005 @cincotti2010. The Prüfer group is classical @prufer @fuchs.

== Conventions <conventions>

A tag such as #lean("cm_comm") marks a statement proved in `lean/Triaxial.lean` @lean4 @mathlib; Appendix A lists every declaration with a certificate of the check. Statements without a tag are proved in the text, or are marked as computed, conjectured or open. Proposals that the community has not yet agreed on are shown in blue boxes, open questions in purple, and common mistakes in red.

Results are credited to the people who found them, with references to their write-ups. Most of these are posts and notes on the |Pleccation Hub server; the earlier LaTeX book @book collects many of them and is archived in this repository.

*Notation.* The following is used throughout; each item is defined where shown.

#align(center, text(size: 0.9em, table(columns: 3, inset: 4.5pt, align: (center, left, left), stroke: 0.5pt + luma(180),
  table.header([*symbol*], [*meaning*], [*where*]),
  [$T$, $T^times$], [the triaxial numbers; the nonzero ones], [@def-num],
  [$sg_x$, $m_x$], [the sign and the magnitude of $x eq.not 0$; $m_0 = 0$], [@def-num],
  [$+3$, $-3$, $|3$], [the numbers $(0, 3)$, $(1, 3)$, $(2, 3)$], [@def-num],
  [$overline(x)$], [the mirror of $x$: $-$ and $|$ exchanged], [@def-mirror],
  [$d(x, y)$], [distance along the tripod], [@def-metric],
  [$x cm y$, $x se y$], [combination; separation (a set of one or two numbers)], [@def-cm, @def-se],
  [$x fu y$, $x fi y$], [fusion; diffusion], [@def-fu],
  [$sg x$], [the number $x$ turned by the sign $sg$, that is $(sg, 1) fu x$; e.g. $-eta$], [@def-fu],
  [$flatsum(x_1, dots, x_n)$], [the flat sum], [@def-flat],
  [$x^n$, $x^((k, r))$], [integer powers; exponent pairs], [@prop-zpow, @def-epow],
  [$log x$], [$(sg_x, ln m_x) in ZZ_3 times RR$], [@def-lg],
)))

Brackets are always written out: since combination is not associative, $a cm b cm c$ has no meaning of its own, and the paper does not use it.

// =====================================================================================================
#part("I", [The triaxial numbers], [Three signs, the four operations, powers and logarithms, and two obstructions.])

= Numbers on the tripod <tripod>

#definition(name: [Triaxial numbers @otoor])[
  A _sign_ is an element of $ZZ_3 = {0, 1, 2}$, written $+ = 0$, $- = 1$ and $| = 2$. A _triaxial number_ is either $0$ or a pair $(sg, m)$ of a sign $sg$ and a real _magnitude_ $m > 0$. We write $T$ for the set of triaxial numbers and $T^times$ for the nonzero ones, $+3$, $-2$, $|4$ for $(0, 3)$, $(1, 2)$, $(2, 4)$, and $sg_x$ and $m_x$ for the sign and magnitude of a nonzero $x$, with $m_0 = 0$. (We avoid writing $|x|$ for the magnitude, since $|$ is a sign.)
] <def-num>
#lean("ANum", "Sign", "pOne", "mOne", "bOne", "size")

The number $0$ has no sign. Two nonzero numbers are equal when their signs and magnitudes agree. The three sets ${(sg, m) : m > 0}$ are the _rays_ of $T$; the community also calls them arms.

#align(center, text(size: 0.9em, table(columns: 4, inset: 5pt, align: center,
  table.header([*sign*], [*in* $ZZ_3$], [*name*], [*fusing by it turns the tripod by* (@fusion)]),
  table.cell(fill: tint.at(0))[$+$], [$0$], [positive], [nothing],
  table.cell(fill: tint.at(1))[$-$], [$1$], [negative], [one third of a turn],
  table.cell(fill: tint.at(2))[$|$], [$2$], [pleccative], [two thirds of a turn],
)))

Signs are added modulo $3$. A sign is not itself a rotation: $-3$ is a negative number in the same sense as on the real line. The rotation appears with multiplication. Fusing by $-1$ (@fusion) moves every ray one place round, $+ -> - -> | -> +$, in the same way that multiplying by $-1$ turns the real line half a turn. Adding signs in $ZZ_3$ records this.

A reader may ask why $-$ is $1$ and $|$ is $2$, rather than the other way round. The choice is a convention, and both are in use: Otoor's draft @otoor uses this one, and the project site uses the other. The map between them gets a name, because it will turn out to be the one symmetry of the whole theory.

#definition(name: [Mirror])[The _mirror_ of $x in T$ is the number $overline(x)$ obtained by exchanging the signs $-$ and $|$: $overline(0) = 0$ and $overline((sg, m)) = (-sg, m)$.] <def-mirror>
#lean("mirror")

The mirror fixes the $+$ ray and reflects the tripod across it. It respects every operation of this paper (@prop-aut), so any statement remains true when $-$ and $|$ are exchanged throughout, and a result proved for $-$ holds for $|$ as well. The only sign with a special role is $+$, which will be the identity of fusion. The situation is that of $i$ and $-i$ in the complex numbers: they cannot be told apart algebraically, and complex conjugation, which exchanges them, is the corresponding symmetry. We use the mirror in this way throughout, and it reappears as squaring of signs (@powers) and in the sign tables (@tables).

#definition(name: [Hedgehog metric @ellie])[
  For $x, y in T$ let $d(x, y) = abs(m_x - m_y)$ if $x$ and $y$ lie on the same ray or one of them is $0$, and $d(x, y) = m_x + m_y$ otherwise.
] <def-metric>
#lean("tdist", "tdist_mk_mk")

The distance is measured along the tripod: a path from one arm to another passes through $0$. With two rays this is the usual distance on $RR$. Most of what follows holds for any number of rays, and we say so where it matters. Any two paths starting from the same point share an initial piece and then separate for good; in the language of metric geometry the tripod is a _tree_.

// =====================================================================================================
= Combination <combination>

== Definition

#definition(name: [Combination @otoor])[
  For nonzero $a = (sg_a, m_a)$ and $b = (sg_b, m_b)$,
  $
  a cm b = cases(
    (sg_a, m_a + m_b) & "if" sg_a = sg_b,
    (sg_a, m_a - m_b) & "if" sg_a eq.not sg_b "and" m_a > m_b,
    (sg_b, m_b - m_a) & "if" sg_a eq.not sg_b "and" m_a < m_b,
    0 & "if" sg_a eq.not sg_b "and" m_a = m_b,
  )
  $
  and $a cm 0 = 0 cm a = a$ for every $a$.
] <def-cm>
#lean("cm")

On one ray this is addition of magnitudes. Between two rays it is a tug of war: the larger magnitude wins by the difference, and equal magnitudes cancel. For example $+5 cm |7 = |2$ and $|5 cm -2 = |3$.

Combination has a geometric description, due to Ellie @ellie. Let $"mid"(x, y)$ be the point halfway along the path from $x$ to $y$ in the hedgehog metric, and for a point $p$ let $2p$ double its magnitude.

#proposition(name: [Twice the midpoint])[For all $x, y in T$, $x cm y = 2 dot "mid"(x, y)$.] <prop-mid>
#lean("half", "half_cm_midpoint")

#proof[If $x$ and $y$ are on the same ray, the midpoint has magnitude $(m_x + m_y) slash 2$ on that ray. Otherwise the path has length $m_x + m_y$, and its midpoint lies at distance $(m_x + m_y) slash 2$ from $x$. If $m_x > m_y$ this point is on the ray of $x$ at magnitude $m_x - (m_x + m_y) slash 2 = (m_x - m_y) slash 2$; if $m_x < m_y$ it is on the ray of $y$ at magnitude $(m_y - m_x) slash 2$; if $m_x = m_y$ it is $0$. Doubling gives @def-cm in each case.]

#figure(
  doodle(size: 220, unit: 13, reach: 7, pts: (
    (armxy(0, 5), $+5$, COL.at(0)), (armxy(2, 7), $|7$, COL.at(2)), (armxy(2, 1), $"mid"$, luma(90)), (armxy(2, 2), $|2$, black),
  ), segs: (((0, 0), armxy(0, 5), 3pt + COL.at(0).lighten(40%)), ((0, 0), armxy(2, 7), 3pt + COL.at(2).lighten(40%)))),
  caption: [$+5$ and $|7$ are $12$ apart along the tripod. The midpoint is $|1$, so $+5 cm |7 = |2$.],
)

== Basic properties

#proposition[
  Combination is commutative, $0$ is its identity, and it commutes with scaling: if every magnitude is multiplied by $t > 0$, so is the result. Moreover $0$ is the only number $e$ with $a cm e = a$ for even one nonzero $a$.
] <prop-basic>
#lean("cm_comm", "zero_isIdentity", "cm_eq_self", "zero_cm", "cm_zero")

#proof[Commutativity and scaling are visible in @def-cm. If $a cm e = a$ with $a eq.not 0$ and $e eq.not 0$, then $e$ on the ray of $a$ would increase the magnitude of $a$, and $e$ on another ray would decrease it or change its sign.]

#lemma(name: [Two opposites])[Every nonzero number has exactly two opposites: if $a = (sg, m)$, the solutions of $a cm x = 0$ are the two numbers of magnitude $m$ on the other rays.] <lem-two-opp>
#lean("two_opposites")

For example $+1 cm -1 = +1 cm |1 = 0$. This single fact rules out associativity.

#proposition[If an operation has an identity $0$ and is associative, opposites are unique. Hence combination is not associative.] <prop-inv-unique>
#lean("inverse_unique", "IsIdentity", "identity_unique", "cm_not_assoc")

#proof[If $x cm y = x cm z = 0$ and the operation were associative, then $y = y cm (x cm z) = (y cm x) cm z = 0 cm z = z$. Combination has two different opposites $-1$ and $|1$ of $+1$. Explicitly, $(+1 cm |1) cm -1 = 0 cm -1 = -1$, but $+1 cm (|1 cm -1) = +1 cm 0 = +1$.]

#gotcha[Removing brackets from a sum of three terms is not allowed in general. $(+1 cm |1) cm -1$ and $+1 cm (|1 cm -1)$ are different numbers. Without brackets, $a cm b cm c$ means the flat sum of @flat.]

== Combination is forced

Why this definition? Any addition on the tripod should add magnitudes along each ray, as on the real line. Combination does that, but @prop-inv-unique shows it is not associative. The two results of this subsection show that this is not a defect of the particular definition: no reasonable addition on three rays is associative, and among those that are not, combination is singled out. Mirabelle proved the first @mirabelle; the proof below is Olivia Maxwell's @olivia.

#theorem(name: [Mirabelle's theorem])[
  There is no operation $ast.op$ on $T$ that is continuous (for the hedgehog metric), commutative and associative, and adds magnitudes on each ray: $(sg, r) ast.op (sg, s) = (sg, r + s)$.
] <thm-mirabelle>

#proof[
  Suppose $ast.op$ is such an operation.
  + _$0$ is an identity._ For $x = (sg, r)$, $x ast.op 0 = lim_(t -> 0) (sg, r) ast.op (sg, t) = lim_(t -> 0) (sg, r + t) = x$, and $0 ast.op 0 = 0$ in the same way. By commutativity $0 ast.op x = x$.
  + _Opposites exist._ Let $sg eq.not tau$ be two rays and $gamma(t) = (sg, 1 - t) ast.op (tau, t)$ for $t in [0, 1]$. This path is continuous, $gamma(0) = (sg, 1)$ and $gamma(1) = (tau, 1)$. Every path from one ray to another passes through $0$, so $gamma(t_0) = 0$ for some $t_0 in (0, 1)$. With $alpha = 1 - t_0 > 0$ and $beta = t_0 > 0$ we have $(sg, alpha) ast.op (tau, beta) = 0$.
  + _Opposites scale._ Let $n >= 1$ and $u = (sg, alpha slash n) ast.op (tau, beta slash n)$. By associativity and commutativity the $n$-fold product $u ast.op dots.c ast.op u$ equals $(sg, alpha) ast.op (tau, beta) = 0$. If $u eq.not 0$, the $n$-fold product of $u$ would be $u$'s ray with $n$ times its magnitude, which is not $0$. So $u = 0$. Taking $p$-fold products of $u = 0$ gives $(sg, q alpha) ast.op (tau, q beta) = 0$ for every rational $q = p slash n > 0$, and by continuity for every real $q > 0$.
  + _Contradiction._ Fix $b = (tau, m)$. Step 3 gives an opposite $a$ of $b$ on ray $sg$, and the same argument with the third ray $sg'$ gives an opposite $c$ of $b$ on $sg'$. Then $a = a ast.op 0 = a ast.op (b ast.op c) = (a ast.op b) ast.op c = 0 ast.op c = c$, which is impossible since $a$ and $c$ lie on different rays.
]

So an addition on the tripod that adds magnitudes along each ray must give up continuity or associativity. Combination gives up associativity. Ellie showed that, among the operations that give it up, combination is distinguished.

#proposition(name: [Non-expansiveness @ellie])[
  Combination does not increase distances: $d(x cm z, y cm z) <= d(x, y)$. Conversely, every operation $ast.op$ that has identity $0$, adds magnitudes along each ray, and does not increase distances in either argument is combination.
] <prop-nonexp>

#proof[
  By @prop-mid, $x cm z = 2 "mid"(x, z)$, and doubling all magnitudes doubles all distances, so it suffices to show $d("mid"(x, z), "mid"(y, z)) <= d(x, y) slash 2$. The paths from $z$ to $x$ and from $z$ to $y$ share an initial piece, up to a point $w$, and then separate. Let $p = d(z, w)$, $u = d(w, x)$ and $v = d(w, y)$, so $d(x, y) = u + v$. The two midpoints lie at distances $(p + u) slash 2$ and $(p + v) slash 2$ from $z$ along the two paths. If neither is past $w$, or exactly one is, they are $abs(u - v) slash 2$ apart; if both are past $w$, they are $(u + v) slash 2 - p$ apart. In every case the distance is at most $(u + v) slash 2$.

  For the converse, on one ray $ast.op$ adds magnitudes by assumption. Let $x$ and $y$ be nonzero on different rays and $s = x ast.op y$. Then $d(x, s) = d(x ast.op 0, x ast.op y) <= d(0, y) = m_y$ and similarly $d(s, y) <= m_x$, while $d(x, y) = m_x + m_y$. By the triangle inequality both bounds are equalities, so $s$ lies on the path from $x$ to $y$ at distance $m_y$ from $x$, which is $x cm y$.
]

== When brackets matter <assoc>

Brackets never matter on one ray. On two rays they do not matter either: identifying one ray with the positive and the other with the negative real numbers turns combination into ordinary addition.

#lemma(name: [One or two rays])[If $a$, $b$ and $c$ lie on at most two rays, then $(a cm b) cm c = a cm (b cm c)$.] <lem-two-rays>
#lean("cm_assoc_same_sign", "cm_assoc_two_rays")

#proof[Let the rays be $sg$ and $tau$ and define $phi(sg, m) = m$, $phi(tau, m) = -m$, $phi(0) = 0$. Then $phi$ is injective on these two rays together with $0$, and $phi(x cm y) = phi(x) + phi(y)$ by @def-cm. Since real addition is associative, so is combination on these numbers.]

With three rays the answer depends on the magnitudes. The following criterion is due to Ellie @ellie.

#theorem(name: [Middle-weight criterion])[
  Let $a$, $b$, $c$ be nonzero numbers on three different rays, with magnitudes $A$, $B$, $C$. Then $(a cm b) cm c = a cm (b cm c)$ if and only if $B >= A + C$.
] <thm-middle>
#lean("assoc_three_rays")

#proof[
  Write $sg_a$, $sg_b$, $sg_c$ for the three rays and $L = (a cm b) cm c$, $R = a cm (b cm c)$. In each case below the two numbers being combined lie on at most two rays, so we may compute on a real line as in @lem-two-rays.

  + $B >= A + C$. Then $B > A$, so $a cm b = (sg_b, B - A)$, and $L = (sg_b, B - A) cm (sg_c, C)$, which is $(sg_b, B - A - C)$, or $0$ if $B = A + C$. Similarly $b cm c = (sg_b, B - C)$ and $R = (sg_a, A) cm (sg_b, B - C)$ gives the same value. So $L = R$.
  + $B < A$ and $B < C$. Here $a cm b = (sg_a, A - B)$ and $b cm c = (sg_c, C - B)$, so $L$ and $R$ both lie on the line formed by rays $sg_a$ and $sg_c$. Reading $sg_a$ as positive, $L = (A - B) - C$ and $R = A - (C - B)$. These differ by $2B > 0$.
  + $A <= B < C$. Then $L = (sg_b, B - A) cm (sg_c, C)$ (or $c$ itself if $A = B$) lies on ray $sg_c$ with magnitude $C - B + A$. And $R = (sg_a, A) cm (sg_c, C - B)$ is either on ray $sg_c$ with magnitude $C - B - A$, or on ray $sg_a$, or $0$. Since $A > 0$, $R eq.not L$.
  + $C <= B < A$. This is case 3 with the roles of $a$ and $c$ exchanged: $L = (sg_a, A - B) cm (sg_c, C)$ has value $A - B - C$ on the line of $sg_a$ and $sg_c$, while $R = (sg_a, A) cm (sg_b, B - C)$ lies on ray $sg_a$ with magnitude $A - B + C$. These differ because $C > 0$.
  + $B >= A$, $B >= C$ and $B < A + C$. Then $L = (sg_b, B - A) cm (sg_c, C)$ lies on ray $sg_c$ with magnitude $A + C - B$, and $R = (sg_a, A) cm (sg_b, B - C)$ lies on ray $sg_a$ with the same magnitude. They are on different rays, so $L eq.not R$.

  The five cases cover all possibilities, and only the first gives $L = R$.
]

In words: the brackets do not matter exactly when the middle term outweighs the other two together. The two results are never far apart. Ellie found that $d(L, R) = 2 max(0, min(A, B, C, A + C - B))$ (checked numerically), and @thm-gap below gives the matching statement for the flat sum.

== The flat sum <flat>

To add three or more numbers without choosing brackets, the community uses the _flat sum_. Olivia Maxwell and kurbusmax write it with square brackets, and adopt the convention that a sum written without brackets, $a cm b cm c$, means the flat sum @olivia @book.

#definition(name: [Flat sum])[
  For a finite list $x_1, dots, x_n$ of triaxial numbers, the _ray totals_ $t_+$, $t_-$, $t_|$ are the sums of the magnitudes of the terms on each ray. Let $t_1 >= t_2 >= t_3$ be the ray totals in decreasing order, with $t_1$ the total of ray $sg$. Then
  $
  flatsum(x_1, dots, x_n) = cases((sg, t_1 - t_2) & "if" t_1 > t_2, 0 & "if" t_1 = t_2.)
  $
] <def-flat>

Subtracting the smallest total $t_3$ from all three totals does not change the result, which is why the flat sum is also described as "cancel what all three rays have in common, then let the other two pull". For example $flatsum(+10, -2, |5) = +5$, since the totals are $10, 2, 5$.

#proposition[The flat sum does not depend on the order of its terms, ignores zero terms, and agrees with combination on two terms: $flatsum(x, y) = x cm y$. If all terms lie on at most two rays, it agrees with every bracketing of combination.] <prop-flat>

#proof[The totals depend only on the multiset of terms. For two terms the totals are $m_x$ and $m_y$ (or $m_x + m_y$ on one ray), and the definition reduces to @def-cm. On two rays both the flat sum and every bracketing equal the image under the map $phi$ of @lem-two-rays of the real sum of the terms.]

The flat sum of three terms on three rays can differ from both bracketings. For $+3$, $|5$, $-4$:
$
(+3 cm |5) cm -4 = -2, quad quad +3 cm (|5 cm -4) = +2, quad quad flatsum(+3, |5, -4) = |1,
$
one answer on each ray. Olivia Maxwell found that the bracketings never stray far from the flat sum @olivia; the bound is in fact an equality.

#theorem(name: [Bracket gap])[
  Let $a$, $b$, $c$ be nonzero numbers on three different rays, and let $C$ be the smallest of their magnitudes. Then every bracketing of $a$, $b$, $c$, in any order, lies at distance exactly $C$ from $flatsum(a, b, c)$.
] <thm-gap>

#proof[
  Relabel so that the magnitudes are $A >= B >= C$ on rays $sg_a, sg_b, sg_c$. The flat sum is $(sg_a, A - B)$, or $0$ if $A = B$. A bracketing combines two of the terms first.
  + $a$ and $b$ first: $a cm b = (sg_a, A - B)$, and combining with $(sg_c, C)$ gives $(sg_a, A - B - C)$, $0$, or $(sg_c, C - A + B)$. The distance from $(sg_a, A - B)$ is $C$ in each case (in the last, the path runs through $0$: $(A - B) + (C - A + B) = C$).
  + $b$ and $c$ first: $b cm c = (sg_b, B - C)$ or $0$, and combining with $a$ gives $(sg_a, A - B + C)$, at distance $C$.
  + $a$ and $c$ first: $a cm c = (sg_a, A - C)$ or $0$, and combining with $(sg_b, B)$ gives $(sg_a, A - C - B)$ or a number on $sg_b$ of magnitude $B - A + C$; either way the distance is $C$.
]

It follows that two bracketings are at most $2C$ apart, in agreement with Ellie's formula above. The flat sum is not, however, a consensus of the bracketings. For the four terms $+1$, $-1$, $+1$, $|1$ all five bracketings give $0$, while $flatsum(+1, -1, +1, |1) = +1$ (computed by enumeration).

*The order of a sum.* Claud drew combination of three numbers on the three rays as a picture in three dimensions, colouring each point by the ray of the answer, and observed that the picture is lopsided @claud. The reason is that combining two numbers first leaves only their difference, which tends to be small, so the number combined last tends to win.

#proposition[Choose magnitudes $A$, $B$, $C$ independently and uniformly in $(0, 1)$ for numbers on three different rays, and combine them as $(a cm b) cm c$. The result lies on the ray of $c$ with probability $2 slash 3$, and $(a cm b) cm c = a cm (b cm c)$ with probability $1 slash 6$.]

#proof[$|A - B|$ has density $2(1 - t)$ on $(0, 1)$, and the result lies on the ray of $c$ when $C > |A - B|$, which has probability $integral_0^1 2(1 - t)(1 - t) dif t = 2 slash 3$. By @thm-middle the two bracketings agree when $B >= A + C$, an event of probability $integral_0^1 integral_0^b (b - a) dif a dif b = 1 slash 6$.]

Both values were also confirmed by simulation (200,000 random triples). When three or more numbers on three rays are added two at a time, the order of the additions therefore affects the result systematically, and the flat sum is the order-free alternative.

// =====================================================================================================
= Separation <separation>

Separation undoes combination by solving an equation @otoor @ellie.

#definition(name: [Separation])[For $a, b in T$, $a se b = {x in T : b cm x = a}$.] <def-se>
#lean("se", "mem_se")

#theorem(name: [Separation table])[
  For all $a, b in T$,
  $
  a se b = cases(
    {a} & "if" b = 0,
    "the two opposites of" b & "if" a = 0 eq.not b,
    {(sg_a, m_a + m_b)} & "if" a eq.not 0 "and" sg_a eq.not sg_b,
    {(sg_a, m_a - m_b)} & "if" sg_a = sg_b "and" m_a > m_b,
    {0} & "if" a = b eq.not 0,
    "the two opposites of" (sg_b, m_b - m_a) & "if" sg_a = sg_b "and" m_a < m_b.
  )
  $
  In particular $a se b$ always has one or two elements.
] <thm-se>
#lean("se_zero_right", "se_zero_left", "two_opposites", "se_diff", "se_same_gt", "se_self", "se_same_lt", "se_nonempty", "se_ncard_le_two")

#proof[
  The first line holds because $0$ is the identity, and the second is @lem-two-opp. Now let $a$ and $b$ be nonzero, and look for $x$ with $b cm x = a$.
  - If $sg_a eq.not sg_b$: the result of $b cm x$ lies on the ray of $a$, so $x$ must win the tug of war. If $x$ were on the ray of $b$, the result would be on that ray; if on the third ray, the result would be on that ray. So $x = (sg_a, m)$ with $m - m_b = m_a$, which gives the unique solution $(sg_a, m_a + m_b)$.
  - If $sg_a = sg_b$ and $m_a > m_b$: $x$ must add to $b$ along their common ray, so $x = (sg_a, m_a - m_b)$. A number on another ray would decrease the magnitude.
  - If $a = b$: $x = 0$, since any nonzero $x$ changes $b$.
  - If $sg_a = sg_b$ and $m_a < m_b$: $x$ must lie on another ray and pull $b$ down to $m_a$, so $x$ has magnitude $m_b - m_a$ and either of the two other signs. These are the two opposites of $(sg_b, m_b - m_a)$.
]

For example $+2 se +9 = {-7, |7}$ and $|1 se |2 = {+1, -1}$.

#proposition(name: [Separation measures distance @ellie])[Every element of $a se b$ has magnitude $d(a, b)$.] <prop-se-dist>
#lean("size_of_mem_se", "tdist_cm_left")

#proof[Combining with $x$ moves a number by exactly $m_x$: $d(b, b cm x) = m_x$. This follows from @def-cm by checking the four cases. If $b cm x = a$, then $m_x = d(b, a)$.]

#figure(
  pair(
    labelled[$|1 se |2 = {+1, -1}$][#doodle(size: 170, unit: 24, reach: 2, pts: (
      (armxy(2, 2), $b$, COL.at(2)), (armxy(2, 1), $a$, COL.at(2)),
      (armxy(0, 1), $+1$, COL.at(0)), (armxy(1, 1), $-1$, COL.at(1)),
    ))],
    labelled[$a se |2$ has two answers][#doodle(size: 170, unit: 24, reach: 2, pts: (
      (armxy(2, 2), $b = |2$, COL.at(2)), ((0, 0), $a = 0$, black),
    ), segs: (((0, 0), armxy(2, 2), 6pt + rgb("#D9822B").lighten(30%)),))],
  ),
  caption: [Left: two numbers pull $|2$ back to $|1$; both have magnitude $1 = d(|1, |2)$. Right: for $b = |2$, every $a$ on the orange segment, from $0$ up to but not including $|2$, has two answers.],
)

#gotcha[Separation is not "combine with the negative". Since every number has two opposites, the negative is a set, $N(+2) = {-2, |2}$, and combining with it can give a wrong answer: $-3 cm N(+2) = {-5, -1}$, but only $-5$ solves $+2 cm x = -3$. Ellie showed that the two methods agree except when $a$ and $b$ are nonzero on different rays @ellie. Nor can one opposite be chosen consistently as "the" negative: pairing the three rays two by two is impossible, so for some number the negative of the negative would not be the number itself.]

#gotcha[Simplifying a flat equation term by term loses solutions. In $flatsum(+10, -2, x) = +5$, replacing $+10$ and $-2$ by $+8$ suggests $x = |3$, but $flatsum(+10, -2, |3) = +7$. The correct method, which Olivia Maxwell calls the _ray-pool method_ @olivia, keeps the three ray totals $(10, 2, 0)$ and tests $x$ on each ray; the solutions are $x = -3$ and $x = |5$. Flat equations can even have intervals of solutions: $flatsum(+10, -5, |r) = +5$ for every $0 <= r <= 5$.]

== Assimilation

Since brackets matter (@assoc), it is natural to look for an operation that moves them: one that computes $a cm (b cm c)$ from $a cm b$ and $c$. Following k @kassim (the name _assimilation_ is due to Vandell), call an operation $smash$ an _assimilation_ if
$
a cm (b cm c) = (a cm b) smash c quad "for all" a, b, c.
$
k observed that one case works, with separation undoing the cancellation caused by the brackets.

#proposition(name: [Assimilation @kassim])[If $a$, $b$, $c$ lie on three different rays with $m_a > m_b >= m_c$, then $a cm (b cm c) in (a cm b) se c$. (Here $(a cm b) se c$ has a single element, by @thm-se.)]
#lean("k_case_one")

In general no assimilation exists, because $a cm b$ forgets too much.

#theorem[There is no operation $smash$ on $T$ with $a cm (b cm c) = (a cm b) smash c$ for all $a, b, c$.]
#lean("no_assimilation")

#proof[Take $c = |1.5$. Then $+1 cm (-1 cm |1.5) = +1 cm |0.5 = +0.5$ and $+2 cm (-2 cm |1.5) = +2 cm |0.5 = +1.5$. But $+1 cm -1 = +2 cm -2 = 0$, so the right-hand side would be $0 smash |1.5$ in both cases.]

In k's second case, sub-case 2, the step $a cm b = (sg_a, m_a - m_b)$ requires $m_a >= m_b$, which fails there; for example $+1 cm (-3 cm |2.5) = +0.5$ while $(+1 cm -3) se |2.5 = {-4.5}$.

// =====================================================================================================
= Fusion and diffusion <fusion>

== Definition

#definition(name: [Fusion and diffusion @otoor])[
  For nonzero $a = (sg_a, m_a)$ and $b = (sg_b, m_b)$, the _fusion_ is $a fu b = (sg_a + sg_b, m_a m_b)$, and $0 fu x = x fu 0 = 0$. For $b eq.not 0$ the _diffusion_ is $a fi b = (sg_a - sg_b, m_a slash m_b)$, with $0 fi b = 0$.
] <def-fu>
#lean("fu", "fu_zero", "zero_fu", "fi")

#proposition[
  Fusion is commutative and associative with identity $+1$. Every nonzero $a = (sg, m)$ has the unique inverse $a^(-1) = (-sg, 1 slash m)$, and $a fi b = a fu b^(-1)$. There are no zero divisors.
] <prop-fu-group>
#lean("fu_comm", "fu_assoc", "pOne_isIdentity", "inv", "fu_inv", "inv_unique", "fi_fu", "fi_eq_fu_inv")

#proof[Signs are added in the group $ZZ_3$ and magnitudes multiplied in the group of positive reals; both are commutative and associative, with identities $0$ and $1$ and inverses $-sg$ and $1 slash m$. A product of nonzero numbers has positive magnitude, so it is nonzero.]

So $-1 fu -1 = (1 + 1, 1) = |1$, not $+1$. #lean("mOne_sq") Fusing by $(sg, 1)$ turns a number by $sg$ without changing its magnitude, and we write $sg x$ for $(sg, 1) fu x$. This extends the notation $+3$, $-3$, $|3$: for instance $-(+3) = -3$, but $-(-3) = |3$, so $-x$ is $x$ turned by a third of a turn, not an opposite of $x$. The full sign tables of fusion and diffusion are below; in this and every later sign table the column is $a$ and the row is $b$.

#pair(otable($fu$, (a, b) => a + b, cs: 26pt), otable($fi$, (a, b) => a - b, cs: 26pt))

#gotcha[A negative times a negative is not positive here: $-1 fu -1 = |1$. The rule "signs add in $ZZ_3$" forces it, and @prop-fu-forced shows that no reasonable alternative exists.]

== Distributivity

#theorem(name: [Distributivity @otoor])[
  For all $a, b, c in T$,
  $
  a fu (b cm c) = (a fu b) cm (a fu c) quad "and" quad (a cm b) fu c = (a fu c) cm (b fu c).
  $
  Fusion by a nonzero number also distributes over separation (as sets), and diffusion distributes on the right: $(a cm b) fi c = (a fi c) cm (b fi c)$ for $c eq.not 0$.
] <thm-distrib>
#lean("fu_cm", "cm_fu", "fu_se", "fi_cm", "inv_fu_fu")

#proof[
  By commutativity it suffices to prove the first identity. If $a$, $b$ or $c$ is $0$ both sides reduce to the same thing, so let all three be nonzero and write $a = (sg_a, m_a)$, $b = (sg_b, m_b)$, $c = (sg_c, m_c)$.
  + $sg_b = sg_c$. Then $b cm c = (sg_b, m_b + m_c)$ and $a fu (b cm c) = (sg_a + sg_b, m_a (m_b + m_c))$. On the other side $a fu b = (sg_a + sg_b, m_a m_b)$ and $a fu c = (sg_a + sg_c, m_a m_c)$ have the same sign, so their combination is $(sg_a + sg_b, m_a m_b + m_a m_c)$, which is the same.
  + $sg_b eq.not sg_c$ and $m_b > m_c$. Then $b cm c = (sg_b, m_b - m_c)$, so $a fu (b cm c) = (sg_a + sg_b, m_a (m_b - m_c))$. The signs $sg_a + sg_b$ and $sg_a + sg_c$ differ and $m_a m_b > m_a m_c$, so $(a fu b) cm (a fu c) = (sg_a + sg_b, m_a m_b - m_a m_c)$.
  + $sg_b eq.not sg_c$ and $m_b < m_c$. As in case 2 with $b$ and $c$ exchanged; both sides equal $(sg_a + sg_c, m_a (m_c - m_b))$.
  + $sg_b eq.not sg_c$ and $m_b = m_c$. Then $b cm c = 0$, and $a fu b$, $a fu c$ have different signs and equal magnitudes, so both sides are $0$.
  For separation, $x in b se c$ means $c cm x = b$; applying the first identity, $(a fu c) cm (a fu x) = a fu b$, so $a fu x in (a fu b) se (a fu c)$, and fusing by $a^(-1)$ gives the converse. The statement for diffusion follows because $x fi c = x fu c^(-1)$.
]

Geometrically, fusing by a nonzero $a$ turns the whole tripod by $sg_a$ and stretches it by $m_a$. This keeps "same ray or not" and "which magnitude is larger", which is everything the tug of war depends on (@fig-turn).

#figure(
  pair(
    labelled[before: $b = +3$, $c = |1$][#doodle(size: 160, unit: 13, reach: 6, pts: (
      (armxy(0, 3), $b$, COL.at(0)), (armxy(2, 1), $c$, COL.at(2)), (armxy(0, 2), $b cm c$, black),
    ))],
    text(size: 1.4em)[$limits(arrow.long)^(fu -2)$],
    labelled[after fusing by $-2$][#doodle(size: 160, unit: 13, reach: 6, pts: (
      (armxy(1, 6), $-6$, COL.at(1)), (armxy(0, 2), $+2$, COL.at(0)), (armxy(1, 4), $-4$, black),
    ))],
  ),
  caption: [Fusing by $-2$ turns the picture a third of a turn and doubles every magnitude, so the tug of war has the same outcome: $-6 cm +2 = -4 = -2 fu (+3 cm |1)$.],
) <fig-turn>

Diffusion does not distribute on the left: $+1 fi (+1 cm +1) = +1 slash 2$, while $(+1 fi +1) cm (+1 fi +1) = +2$. #lean("fi_not_left_distrib")

== Uniqueness of fusion

Was fusion the only possible choice? The following results are due to Ellie @ellie.

#proposition(name: [Fusion is forced])[
  + Every map $T -> T$ that preserves combination is either $0$ or of the form $(sg, m) |-> (pi(sg), c m)$ for some $c > 0$ and some permutation $pi$ of the three signs.
  + Consequently every associative multiplication that distributes over combination and is not identically zero is fusion, up to the choice of which sign is the identity and a rescaling.
] <prop-fu-forced>

_Sketch._ For (2): multiplying by a fixed number preserves combination by distributivity, so by (1) it permutes the signs and scales the magnitudes. Associativity makes the permutations obtained in this way a group acting simply transitively on three signs, and the only such group is the cyclic group of order $3$, which is addition in $ZZ_3$. Both parts are written out by Ellie but not yet formalised.

The symmetries of the whole theory are now easy to find. An _automorphism_ is a bijection $f : T -> T$ with $f(x cm y) = f(x) cm f(y)$ and $f(x fu y) = f(x) fu f(y)$ for all $x, y$.

#proposition(name: [The mirror is the only symmetry])[The automorphisms of $(T, cm, fu)$ are the identity and the mirror. In particular $overline(x cm y) = overline(x) cm overline(y)$ and $overline(x fu y) = overline(x) fu overline(y)$.] <prop-aut>
#lean("mirror_cm", "mirror_fu")

#proof[The mirror is an automorphism: it negates signs in $ZZ_3$, which respects addition of signs and therefore fusion, and it keeps "same ray or not" and all magnitudes, which is all that combination depends on. Conversely, let $f$ be an automorphism. Since $f$ is a bijection preserving fusion, it fixes the identity $+1$ and the absorbing element $0$. The cubes are exactly the numbers on the $+$ ray, since $(sg, m)^3 = (3 sg, m^3) = (0, m^3)$, and $f$ preserves cubes, so $f$ maps the $+$ ray onto itself. There combination adds and fusion multiplies magnitudes, so on the $+$ ray $f$ is an additive and multiplicative bijection of the positive reals. Being additive with positive values, it is increasing, hence of the form $m |-> c m$, and multiplicativity gives $c = 1$. Finally $f(-1)^3 = f((-1)^3) = f(+1) = +1$, so $f(-1)$ is $-1$ or $|1$ (not $+1$, since $f$ is injective). Every number is $(sg, 1) fu (+m)$ or $0$, and $(sg, 1)$ is a power of $-1$, so $f$ is determined by $f(-1)$: it is the identity if $f(-1) = -1$ and the mirror if $f(-1) = |1$.]

Lean proves that the mirror is an automorphism; that there are no others is proved only here.

== The whole structure <structure>

We can now say what kind of algebraic object $T$ is. Recall the standard names for a set with one binary operation, a _magma_. A magma is a _semigroup_ if the operation is associative, and a _monoid_ if it also has an identity. It is a _quasigroup_ if every equation $b dot x = a$ and $x dot b = a$ has exactly one solution, and a _loop_ if it is a quasigroup with an identity. A _group_ is an associative loop, equivalently a monoid in which every element has an inverse.

#proposition(name: [The structure of $(T, cm)$])[
  $(T, cm)$ is a commutative magma with identity $0$ in which every equation $b cm x = a$ has one or two solutions. It is not associative, not cancellative, and not a quasigroup. In particular it is neither a monoid nor a loop, and so not a group.
] <prop-cm-structure>
#lean("cm_comm", "zero_isIdentity", "se_nonempty", "se_ncard_le_two", "cm_not_assoc")

#proof[
  Commutativity and the identity are @prop-basic. The solutions of $b cm x = a$ form the separation $a se b$, which has one or two elements by @thm-se. Associativity fails by the example $(+1 cm |1) cm -1 = -1$ and $+1 cm (|1 cm -1) = +1$. Cancellation fails because $|2 cm +1 = |1 = |2 cm -1$ with $+1 eq.not -1$; the same equation shows that $|2 cm x = |1$ has two solutions, so $(T, cm)$ is not a quasigroup. A loop is a quasigroup, a monoid is associative, and a group is both.
]

Some weak forms of associativity do hold. Every bracketing of terms that lie on at most two rays gives the same result (@lem-two-rays), so $(T, cm)$ is _power-associative_ (all bracketings of $x cm x cm dots.c cm x$ agree) and _flexible_ ($x cm (y cm x) = (x cm y) cm x$). Associativity fails only when all three rays are involved, and @thm-middle says exactly when.

#proposition(name: [The structure of $(T, fu)$])[
  $(T, fu)$ is a commutative monoid with identity $+1$, in which $0$ is absorbing. The nonzero numbers $T^times = T without {0}$ form an abelian group, and
  $
  T^times tilde.equiv ZZ_3 times RR_(>0) tilde.equiv ZZ_3 times RR,
  $
  where the second isomorphism is $(sg, m) |-> (sg, ln m)$, the logarithm of @def-lg. So $(T, fu)$ is a group with a zero adjoined.
] <prop-fu-structure>
#lean("fu_comm", "fu_assoc", "pOne_isIdentity", "fu_inv", "lg_fu", "lg_inj", "lg_surj")

#proof[
  Commutativity, associativity, the identity and inverses are @prop-fu-group. On nonzero numbers fusion adds signs in $ZZ_3$ and multiplies magnitudes in $RR_(>0)$, which is the product group $ZZ_3 times RR_(>0)$, and the natural logarithm is an isomorphism $RR_(>0) -> RR$. Finally $0 fu x = 0$ for every $x$ by definition.
]

So the whole set $T$ is not a group under either operation: under $cm$ it is only a commutative magma with identity, and under $fu$ the element $0$ has no inverse. Taken together, $(T, cm, fu)$ satisfies every axiom of a field except two: combination is not associative, and opposites are not unique (every nonzero number has two). The table below summarises the comparison with the real numbers.

#align(center, table(columns: 4, align: (left, center, center, center), stroke: 0.5pt + luma(180), inset: (x: 6pt, y: 4pt),
  [], [*$(RR, +)$*], [*$(T, cm)$*], [*$(T, fu)$*],
  [closed, commutative], [yes], [yes], [yes],
  [identity], [$0$], [$0$], [$+1$],
  [associative], [yes], [no; yes on two rays], [yes],
  [inverses], [one each], [two each (for $x eq.not 0$)], [one each, except $0$],
  [$b dot x = a$ solvable], [uniquely], [one or two solutions], [uniquely, for $b eq.not 0$],
  [cancellative], [yes], [no], [yes, for nonzero],
  [name], [abelian group], [commutative unital magma], [abelian group with zero],
))

Fusion distributes over combination on both sides (@thm-distrib), so $(T, cm, fu)$ is a commutative, non-associative analogue of a field. Signs that combine without forming a group are studied for any number of signs in the multisign algebra @multisign.

// =====================================================================================================
= Powers, roots and logarithms <powers>

== Integer powers

Powers are repeated fusion @otoor: $a^0 = +1$, $a^(n + 1) = a^n fu a$, and $a^(-n) = (a^(-1))^n$.

#proposition[
  For nonzero $a = (sg, m)$ and $n in ZZ$, $a^n = (n sg, m^n)$: the sign is multiplied by $n$ in $ZZ_3$ and the magnitude is raised to the power $n$. The usual laws hold: $a^(p + q) = a^p fu a^q$, $a^(p q) = (a^p)^q$ and $(a fu b)^n = a^n fu b^n$.
] <prop-zpow>
#lean("zpow", "zpow_succ", "zpow_one", "zpow_zero", "zpow_add", "zpow_neg", "zpow_mul", "fu_zpow", "zpow_sign_add_three")

#proof[Induction on $n$, using @prop-fu-group. The laws hold separately for the sign in $ZZ_3$ and for the magnitude in the positive reals.]

#example[$(-2)^5$ has sign $5 dot 1 = 2$, that is $|$, and magnitude $32$, so $(-2)^5 = |32$. Repeated fusion gives the same: $-2$, $|4$, $+8$, $-16$, $|32$.]

The powers of $+2$, $-2$ and $|2$ for $n = -2, dots, 8$:

#{
  let ns = range(-2, 9)
  let mag(n) = if n >= 0 { $#calc.pow(2, n)$ } else { $1/#calc.pow(2, -n)$ }
  set text(size: 0.85em)
  align(center, table(
    columns: (auto,) + (27pt,) * ns.len(), align: center + horizon, inset: (x: 2pt, y: 5pt),
    [$n$], ..ns.map(n => [$#n$]),
    ..range(3).map(s => ([$(#signs.at(s) 2)^n$],) +
      ns.map(n => table.cell(fill: tint.at(mod3(n * s)))[$#signs.at(mod3(n * s)) #mag(n)$])).flatten(),
  ))
}

Two facts about $ZZ_3$ explain the pattern. Since $3 = 0$, every cube is positive. #lean("cube_sign") Since $2 = -1$, squaring exchanges $-$ and $|$: the square of $a$ has the sign of $overline(a)$, which is also the sign of $a^(-1)$. #lean("zpow_two_sign")

== Logarithms

Otoor's draft @otoor defined $a^b = exp(b ln a)$ with $exp$ given by its series. This does not work, for two reasons. First, a logarithm that turns fusion into combination cannot see the sign. #lean("log_forgets_sign") If $ln(a fu b) = ln a cm ln b$, then $ln(+1) = 0$; and $ln(-1)$ must also be $0$, because otherwise $ln(|1) = ln(-1) cm ln(-1)$ would double it and $ln(+1) = ln(|1) cm ln(-1)$ would triple it. Second, there is no non-constant map in the other direction either (@thm-no-hom). #lean("no_exponential")

What does work is to keep the sign beside the logarithm of the magnitude, which is the isomorphism of @prop-fu-structure. Here and below, $ZZ_3 times RR$ is a group under componentwise addition, and its elements are pairs $(k, x)$ with $k in ZZ_3$ and $x in RR$: the same shape as a nonzero number $(sg, m)$, with the magnitude replaced by its logarithm.

#definition(name: [Logarithm])[For $a = (sg, m) eq.not 0$, let $log a = (sg, ln m) in ZZ_3 times RR$.] <def-lg>
#lean("lg")

#proposition[$log$ is a bijection from $T^times$ to $ZZ_3 times RR$ with $log(a fu b) = log a + log b$ and $log(a^n) = n log a$.] <prop-lg>
#lean("lg_fu", "lg_zpow", "lg_inj", "lg_surj")

#figure(
  box(width: 360pt, height: 125pt, {
    let x0 = -0.4
    let x1 = 2.2
    let X(x) = 36pt + (x - x0) / (x1 - x0) * 310pt
    let Y(k) = (20 + k * 38) * 1pt
    for k in range(3) {
      place(top + left, line(start: (36pt, Y(k)), end: (350pt, Y(k)), stroke: 1.2pt + COL.at(k)))
      place(top + left, dx: 14pt, dy: Y(k) - 8pt, text(fill: COL.at(k), size: 13pt, signs.at(k)))
    }
    place(top + left, line(start: (X(0), 6pt), end: (X(0), Y(2) + 8pt), stroke: (paint: luma(150), dash: "dashed", thickness: 0.6pt)))
    place(top + left, dx: X(0) - 26pt, dy: Y(2) + 9pt, text(size: 8pt, fill: luma(100))[magnitude 1])
    let dot(k, x, lab) = {
      place(top + left, dx: X(x) - 3.5pt, dy: Y(k) - 3.5pt, circle(radius: 3.5pt, fill: COL.at(k)))
      place(top + left, dx: X(x) - 8pt, dy: Y(k) - 17pt, text(size: 9pt, fill: COL.at(k), lab))
    }
    dot(1, calc.ln(2), $-2$)
    dot(2, calc.ln(3), $|3$)
    dot(0, calc.ln(6), $+6$)
  }),
  caption: [The logarithm unrolls the tripod into three parallel lines, one per sign, placing each number at the logarithm of its magnitude. Fusion adds positions and adds line numbers: for $-2 fu |3$, $ln 2 + ln 3 = ln 6$ and $1 + 2 = 0$, so the answer is $+6$.],
)

== Exponents as pairs

An integer exponent does two jobs at once: $a^n = (n sg, m^n)$ multiplies the sign by $n$ modulo $3$ and raises the magnitude to the power $n$. On the real line the same is true modulo $2$, and it is why $(-2)^x$ has no sensible value for most real $x$: the sign needs $x$ modulo $2$, and a real number has no residue modulo $2$. The way out on the tripod is to let two different numbers do the two jobs, one for the sign and one for the magnitude. In terms of the logarithm, $log(a^n) = n log a$ multiplies both components of $(sg, ln m)$ by the same $n$; an exponent pair multiplies them by different amounts.

#definition(name: [Exponent pairs])[For $a = (sg, m) eq.not 0$, $k in ZZ_3$ and $x in RR$, let $a^((k, x)) = (k sg, m^x)$, so that $log(a^((k, x))) = (k sg, x ln m)$.] <def-epow>
#lean("epow")

An integer $n$ corresponds to the pair $(n mod 3, n)$, and then $a^((n mod 3, n)) = a^n$. The pairs form the ring $ZZ_3 times RR$ under componentwise operations, the laws of exponents hold, and every value lies on the tripod. #lean("zpow_eq_epow", "epow_add", "epow_mul", "fu_epow", "epow_size")

#align(center, text(size: 0.9em, table(
  columns: 3, inset: 5pt, align: (center, left, center),
  table.header([*pair*], [*operation*], [*applied to* $-2$]),
  [$(1, 1)$], [identity], [$-2$],
  [$(0, 1)$], [keeps the magnitude, forgets the sign], [$+2$],
  [$(2, 1)$], [the mirror $overline(a)$], [$|2$],
  [$(2, -1)$], [the inverse], [$|1 slash 2$],
  [$(2, 1 slash 2)$], [the square root], [$|sqrt(2)$],
  [$(2, 2)$], [squaring (the integer $2$)], [$|4$],
))) #lean("mirror_eq_epow", "inv_eq_epow", "sqrt_eq_epow")

*Fractional exponents.* The exponent $1 slash 2$ is the pair $(2, 1 slash 2)$, since $(2, 1 slash 2) dot (2, 2) = (1, 1)$. It gives the square root, which is unique: squaring permutes the signs, so no two numbers have the same square (BravoReturns @bravo). #lean("sqrt", "sqrt_sq", "sqrt_unique") The exponent $1 slash 3$ has no pair, because $3$ corresponds to $(0, 3)$ and $(0, 3) dot (k, x)$ has first component $0$. In general an integer $n$ is invertible as an exponent if and only if $3 divides.not n$. #lean("exponent_unit_iff") This is the exponent-side form of the fact that $-1$ and $|1$ have no cube roots on the tripod. #lean("no_cube_root") A single real number cannot serve as an exponent off the $+$ ray at all. #lean("no_real_exponential")

#remark[Olivia Maxwell @olivia defines _scalar powers_ $a^(p slash q)$ for rationals $p slash q$ in lowest terms with $3 divides.not q$, multiplying the sign by $p q^(-1)$ modulo $3$. These are the exponent pairs $(p q^(-1) mod 3, p slash q)$, and the map $p slash q |-> (p q^(-1) mod 3, p slash q)$ is a ring homomorphism from this set of rationals into $ZZ_3 times RR$. Her observation that $(|3)^(0.4999999999)$, $(|3)^(0.5)$ and $(|3)^(0.5000000001)$ lie on three different rays is the failure of continuity predicted by @thm-no-size-sign below.]

// =====================================================================================================
= Two obstructions <walls>

Two results explain why the tripod has no exponential function and no rotation by an arbitrary angle. Both are statements about maps between the structures of @structure: $(T, cm)$, a commutative magma with identity, and $T^times$ under fusion, a group isomorphic to $ZZ_3 times RR$ by the logarithm. The maps of $T$ to itself that preserve combination are fusing by a nonzero number (@thm-distrib), the mirror (@prop-aut), and their composites with rescaling (@prop-fu-forced).

#csquare($(b, c)$, $b cm c$, $(a fu b, a fu c)$, $a fu (b cm c)$, $cm$, $a fu$, $a fu$, $cm$)

== Combination has no image in a group

#theorem(name: [No homomorphism to a group])[
  Let $G$ be a group and $f : T -> G$ a map with $f(x cm y) = f(x) f(y)$ for all $x, y$. Then $f$ is constant, equal to the identity of $G$.
] <thm-no-hom>
#lean("cm_hom_trivial")

#proof[
  + $f(0) = f(0 cm 0) = f(0)^2$, so $f(0)$ is the identity $e$.
  + Fix $m > 0$. Each two of $+m$, $-m$, $|m$ cancel, so $f(+m) f(-m) = f(+m) f(|m) = f(-m) f(|m) = e$.
  + The first two equations show that $f(-m)$ and $f(|m)$ are both the inverse of $f(+m)$, so they are equal. The third then gives $f(-m)^2 = e$. By symmetry every value of $f$ squares to $e$.
  + Every number is a combination of a number with itself: $(sg, m) = (sg, m slash 2) cm (sg, m slash 2)$. So $f(sg, m) = f(sg, m slash 2)^2 = e$.
]

An exponential function would be a map from an additive structure to a multiplicative group turning addition into multiplication. By @thm-no-hom, no map turns combination into fusion except the constant $+1$. #lean("no_exponential") In the language of algebra, the group completion of $(T, cm)$ is trivial. Exponents must therefore come from a group, and the natural one is $ZZ_3 times RR$, where the exponent pairs live.

== Power maps

A power map $a |-> a^e$ should satisfy $(a fu b)^e = a^e fu b^e$, so through $log$ it is an additive map from $ZZ_3 times RR$ to itself. Such a map consists of four parts:

- signs to signs: multiplication by some $k in ZZ_3$;
- magnitudes to magnitudes: for continuous maps, multiplication by some $x in RR$;
- signs to magnitudes: only $0$, because $3 v = 0$ forces $v = 0$ in $RR$;
- magnitudes to signs: only $0$, by the next theorem.

#theorem[Every additive map from $(RR, +)$ to $ZZ_3$ is zero. The same holds with $ZZ_3$ replaced by any finite group of signs.] <thm-no-size-sign>
#lean("no_size_to_sign")

#proof[If $g$ is additive and $x in RR$, then $g(x) = g(3 dot x slash 3) = 3 g(x slash 3) = 0$ in $ZZ_3$. For a finite group of order $N$ use $x = N dot x slash N$.]

So the continuous power maps are exactly the exponent pairs, and every power map sends positive numbers to positive numbers. #lean("power_keeps_positive") The first component of an exponent pair lives in the field $FF_3$: fusion adds signs and powers multiply them.

#pair(
  labelled[fusion adds signs][#otable($fu$, (a, b) => a + b, cs: 24pt)],
  labelled[powers multiply them: the sign of $a^n$][#table(
    columns: (24pt,) * 4, rows: (24pt,) * 4, align: center + horizon,
    [$n$], ..signs,
    ..range(3).map(n => ([$#n$],) + range(3).map(s => signcell(mod3(n * s)))).flatten(),
  )],
)

#remark[Since combination has two opposites, the server asked whether fusion could have a second inverse too, a _pleconator_ $p$ with $p fu a = +1$ and $p fu (+1 fi a) = +1$. It cannot: inverses in a group are unique, so $p = +1 fi a$, then $(+1 fi a)^2 = +1$ and $a = +1$. #lean("pleconator") A second inverse would need fusion to be non-associative, which would also break the laws of exponents.]

#remark[@thm-no-size-sign uses that there are finitely many signs. If the signs fill a whole circle, magnitudes can be sent to signs continuously; that is where $pi$, Euler's formula and $2^(|1)$ belong, and they are treated in `planar.typ`.]

// =====================================================================================================
#part("II", [Further out], [More signs, the golden and plastic numbers, the flat exponential, and sign tables.])

= Nine signs and the Prüfer group <eta>

== Cube roots of $-1$

BravoReturns observed on 5 December 2026 that squaring permutes the signs while cubing sends all of them to $+$ @bravo:

#block(inset: (left: 1.2em), stroke: (left: 1pt + luma(170)), text(size: 0.92em)[
_Squares are invertible in pleccative because $++ = +$, $-- = |$, $|| = -$. There are no repeated signs after squaring, meaning no square root can have two different signs. [...] However, cube roots are not invertible because $+++ = +$, $--- = +$, $||| = +$. [...] The only sign that maintains its original self when cubed is $+$, so $root(3, +1) = +1$. However, the other two aren't so lucky, becoming imaginary: $root(3, -1) = eta$, $root(3, |1) = mu$._])

This is the triaxial analogue of the introduction of $i$. On the real line every square is positive, so $sqrt(-1)$ requires a new number; on the tripod every cube is positive, so $root(3, -1)$ does. #lean("sqrt_unique", "cube_sign", "no_cube_root")

#figure(
  grid(columns: 4, column-gutter: 0.2em, align: center + horizon,
    labelled[two signs][#rays(2, size: 105, len: 30, start: 0deg, col: k => (COL.at(0), COL.at(1)).at(k), lab: k => ($+1$, $-1$).at(k))],
    labelled[with $i$: four][#rays(4, size: 105, len: 30, start: 0deg, col: k => (COL.at(0), luma(120), COL.at(1), luma(120)).at(k), lab: k => ($+1$, $i$, $-1$, $-i$).at(k))],
    labelled[three signs][#rays(3, size: 105, len: 30, col: k => COL.at(k), lab: k => ($+1$, $-1$, $|1$).at(k))],
    labelled[with $eta$: nine][#rays(9, size: 105, len: 30, col: k => ninecol(k), lab: k => [], thick: k => if calc.rem(k, 3) == 0 { 2pt } else { 0.9pt })],
  ),
  caption: [A square root of $-1$ turns two signs into four; a cube root of $-1$ turns three signs into nine. The original signs are drawn thick.],
)

== The nine signs

Since $eta^3 = -1$, the sign of $eta$ is one third of the sign of $-1$. As in @fusion, $-eta$ means $-1 fu eta$ and $|eta$ means $|1 fu eta$. Writing signs in units of the old signs, the nine signs are $0, 1 slash 3, 2 slash 3, dots, 8 slash 3$ modulo $3$; equivalently, multiplying by $3$, they are $ZZ_9$, which is how the Lean file counts them. Fusion still adds signs and multiplies magnitudes. #lean("Sign9", "toNine", "toNine_add", "eta", "mu")

#align(center, text(size: 0.85em, table(columns: 10, inset: 4pt, align: center,
  [sign], ..([$0$], [$1/3$], [$2/3$], [$1$], [$4/3$], [$5/3$], [$2$], [$7/3$], [$8/3$]),
  [name], ..range(9).map(k => table.cell(fill: ninecol(k).lighten(80%))[#ninename.at(k)]),
)))

The powers $x^1, dots, x^9$ of every unit with nine signs (rows are the nine units, columns the powers):

#{
  let ps = range(1, 10)
  align(center, text(size: 0.8em, table(
    columns: (33pt,) * (ps.len()), rows: 17pt, align: center + horizon, inset: 1pt,
    stroke: (x, y) => (rest: 0.5pt + luma(140), top: if y > 0 and calc.rem(y - 1, 3) == 0 { 1.4pt } else { 0.5pt + luma(140) },
      right: if x == 2 or x == 5 { 1.4pt } else { 0.5pt + luma(140) }),
    ..ps.map(p => if p == 1 { [$x$] } else { [$x^#p$] }),
    ..range(9).map(k => ps.map(p => ninecell(p * k))).flatten(),
  )))
}

From the row of $eta$: $eta^2 = mu$, $eta^3 = -1$, $eta^4 = -eta$, $eta^6 = |1 = mu^3$, and $eta^9 = +1$ with no smaller positive power equal to $+1$. These confirm the computations of BravoReturns and luna. #lean("eta_cube", "mu_cube", "mu_eq_eta_sq", "eta_four", "eta_five", "eta_six", "eta_order") Since the $n$-th power multiplies the sign by $n$ in $ZZ_9$:

- the columns $x^2, x^4, x^5, x^7, x^8$ are permutations of the nine signs, so every nine-sign number has a unique square root, fifth root, and so on;
- the columns $x^3$ and $x^6$ send three signs to one, onto the original rays, so cube roots come in threes;
- $x^n = +1$ has $gcd(n, 9)$ solutions among the nine units.

Some questions from the server, with answers:

#{
  set text(size: 0.9em)
  table(columns: (auto, 1fr), inset: 5pt, align: (left, left),
    table.header([*question*], [*answer*]),
    [Is $eta^2 = |1$?], [No: $eta^2 = mu$, with sign $2 slash 3$. It is $eta^6$ that equals $|1$.],
    [Is $mu^2 = eta$?], [No: $mu^2 = eta^4 = -eta$. #lean("mu_sq")],
    [Are there new fourth roots of unity?], [No: $x^4 = +1$ only for $x = +1$, since $gcd(4, 9) = 1$. #lean("fourth_roots_of_one")],
    [Is $eta$ the only cube root of $-1$?], [There are three, $eta$, $-eta$, $|eta$. Choosing one is a convention, as with $i$ and $-i$. #lean("cube_roots_of_mOne")],
    [Do cubes of nine-sign numbers lie on the original rays?], [Always. #lean("cube_on_axes")],
  )
}

== The Prüfer group <sec-prufer>

The number $eta$ has no cube root among the nine signs, #lean("eta_no_cube_root") so the construction can be repeated: $27$ signs, then $81$, and so on, each level containing the previous one. Squares cause no difficulty at any level. #lean("nine_sq_inj")

#figure(
  grid(columns: 4, column-gutter: 0.4em, align: center + horizon,
    labelled[$3$ signs][#rays(3, size: 95, len: 36, col: k => COL.at(k))],
    labelled[$9$ signs][#rays(9, size: 95, len: 36, col: k => ninecol(k), thick: k => if calc.rem(k, 3) == 0 { 2pt } else { 0.8pt })],
    labelled[$27$ signs][#rays(27, size: 95, len: 36, col: k => if calc.rem(k, 9) == 0 { COL.at(calc.quo(k, 9)) } else if calc.rem(k, 3) == 0 { luma(120) } else { luma(190) }, thick: k => if calc.rem(k, 9) == 0 { 2pt } else { 0.6pt })],
    labelled[$81$ signs][#rays(81, size: 95, len: 36, col: k => if calc.rem(k, 27) == 0 { COL.at(calc.quo(k, 27)) } else { luma(200) }, thick: k => if calc.rem(k, 27) == 0 { 2pt } else { 0.4pt })],
  ),
  caption: [The tower of signs. Each level keeps the previous one and adds two new rays between each neighbouring pair.],
)

The union of all levels is the _Prüfer $3$-group_ $ZZ(3^infinity)$ @prufer, the group of fractions of a full turn with a power of $3$ as denominator. The following facts are standard @fuchs (they are not formalised in our Lean file):

+ $ZZ(3^infinity)$ is divisible: every sign has an $n$-th root for every $n >= 1$, and it is the smallest group of signs containing $+, -, |$ with this property. A sign has exactly three cube roots.
+ Half a turn is never a sign, since $1 slash 2$ does not have a power of $3$ as denominator. So neither the real $-1$ nor $i$ appears at any level, and the group, though dense in the circle, is not the circle.
+ The endomorphisms of $ZZ(3^infinity)$ are given by multiplication by $3$-adic integers. Exponent pairs therefore become pairs (3-adic integer, real number) at the top of the tower.
+ @thm-no-size-sign used a fixed finite order $N$. In $ZZ(3^infinity)$ there is no such $N$, and additive maps from $RR$ to $ZZ(3^infinity)$ do exist; but they all depend on the axiom of choice, and every measurable (in particular every continuous) one is zero. Powers of positive numbers remain positive.

#proposal[*Combination with nine rays.* Ellie's description, twice the midpoint along the hedgehog, makes sense for any number of rays; with two rays it is addition on $RR$. With nine rays it is the tug of war of @def-cm unchanged, fusion distributes over it, and the middle-weight criterion holds unchanged (checked on 100,000 random triples; the proof of @thm-middle never uses the number of rays). The cost is that $eta$ cancels $+1$ although their rays are only $40 degree$ apart. The alternative, points $a + b eta + c eta^2$ off the arms, is planar.]

// =====================================================================================================
= The golden and plastic numbers <constants>

Leon asked on the server whether the $n$-th Fibonacci number is $(phi^n - psi^n) slash sqrt(5)$, where $phi = (1 + sqrt(5)) slash 2$ and $psi = (1 - sqrt(5)) slash 2$. It is (Binet's formula). This section asks how much of the formula, and of the equation $x^2 = x + 1$ behind it, survives on the tripod. We show that $phi$ survives, $psi$ splits into two numbers, Binet's formula holds in a modified form, and the natural triaxial analogue of the golden ratio is the plastic number.

== The golden equation

Read $x^2 = x + 1$ with fusion and combination: $x fu x = x cm +1$.

#proposition[On the tripod, $x fu x = x cm +1$ has exactly one solution, $phi = +#num(PHI)$.] <prop-gold>
#lean("gold", "gold_sq", "gold_unique")

#proof[On the $+$ ray the equation is $m^2 = m + 1$, with the unique positive solution $phi$. If $x$ has sign $sg eq.not +$, then $x^2$ has sign $2 sg$, which is $|$ for $sg = -$ and $-$ for $sg = |$; but $x cm +1$ has sign $sg$ or $+$ or is $0$. The signs never match.]

On the real line the equation also has the root $psi = 1 - phi approx -#num(PHI - 1)$. On the tripod, $1 - phi$ is a separation, and since $phi > 1$ it has two values:
$
+1 se phi = {-1 slash phi, |1 slash phi}, quad 1 slash phi = phi - 1 approx #num(PHI - 1).
$
#lean("psi_two") Both values keep the two relations between $phi$ and $psi$: $phi cm psi = +1$, and $phi fu psi$ is an opposite of $+1$. #lean("gold_cm_psi", "gold_fu_psi") Neither solves the golden equation. #lean("psi_not_golden")

== Fibonacci by combination

Define $x_(n + 2) = x_(n + 1) cm x_n$. From $+1, +1$ this is the Fibonacci sequence on the $+$ ray, and any ray works the same way. #lean("cfib", "cfib_one_one") The powers of $phi$ satisfy the recursion because fusion distributes over combination: multiply $phi^2 = phi cm +1$ by $phi^n$. #lean("geom_of_root")

With seeds on two different rays each step is a tug of war, and usually one side eventually wins.

#theorem(name: [Balanced seeds])[From $x_0 = +1$ and $x_1 = -1 slash phi$ (or $|1 slash phi$), the sequence alternates between the two rays and $m_(x_n) = phi^(-n)$:
$
+1, quad -0.618, quad +0.382, quad -0.236, quad +0.146, quad dots
$] <thm-balanced>
#lean("cfib_balanced")

#proof[Since $1 - 1 slash phi = 1 slash phi^2$, each new term is the difference of the previous two magnitudes, which is the next power of $1 slash phi$, and it lies on the ray of the larger one.]

For any other second seed the balance tips: below $1 slash phi$ the $+$ side wins, above it the other side wins (computed).

#figure(
  grid(columns: 3, column-gutter: 0.6em, align: center + bottom,
    labelled[seeds $+1, -0.55$: $+$ wins][#walk(cfibs((0, 1.0), (1, 0.55), 14), 1, luma(110), size: 140, unit: 50)],
    labelled[seeds $+1, -1 slash phi$: balanced][#walk(cfibs((0, 1.0), (1, PHI - 1), 14), 1, luma(110), size: 140, unit: 50)],
    labelled[seeds $+1, -0.7$: $-$ wins][#walk(cfibs((0, 1.0), (1, 0.7), 14), 1, luma(110), size: 140, unit: 50)],
  ),
  caption: [Fibonacci by combination from seeds on two rays. Only the golden ratio keeps the tug of war going, with the terms shrinking towards $0$.],
)

== Binet's formula

Let $psi_n$ be the balanced sequence of @thm-balanced: $psi_0 = +1$, $psi_1 = psi$, $psi_2 = +1 slash phi^2$, and so on.

#theorem(name: [Binet on the tripod])[For every $n >= 1$ and either choice of $psi$, $phi^n se psi_n = sqrt(5) F_n$, where $F_n$ is the $n$-th Fibonacci number.] <thm-binet>
#lean("binet_axes")

For even $n$, $psi_n$ lies on the $+$ ray and separation subtracts; for odd $n$ it lies on another ray and separation adds (@thm-se). This reproduces the alternating sign in the real formula.

#{
  let F = fibs(12)
  let xs = cfibs((0, 1.0), (1, PHI - 1), 9)
  align(center, text(size: 0.85em, table(
    columns: 6, align: center + horizon, inset: 4pt,
    table.header([$n$], [$phi^n$], [$psi_n$], [$phi^n se psi_n$], [$div sqrt(5)$], [$F_n$]),
    ..range(1, 9).map(n => {
      let (s, m) = xs.at(n)
      let r = if s == 0 { calc.pow(PHI, n) - m } else { calc.pow(PHI, n) + m }
      ([$#n$], [$+#num(calc.pow(PHI, n), d: 3)$], table.cell(fill: tint.at(s))[$#signs.at(s)#num(m, d: 3)$],
       [$+#num(r, d: 3)$], [$+#num(r / calc.sqrt(5), d: 3)$], [$#F.at(n)$])
    }).flatten(),
  )))
}

On the real line $psi_n = psi^n$, because $(-1)^2 = +1$. On the tripod the powers of $-1 slash phi$ visit all three rays, since $-1 fu -1 = |1$, so they are not the balanced sequence. The two-step alternation of the real formula has no fusion power behind it here; the triaxial version should be built from cubes.

== The plastic number

On the real line squaring removes the sign, and $x^2 = x + 1$ has one root on each side of $0$. On the tripod cubing removes the sign, so the analogous equation is $x^3 = x cm +1$.

#theorem[The equation $x^3 = x cm +1$ has exactly one solution on each ray: $rho approx +#num(RHO)$, the plastic number, with $rho^3 = rho + 1$; and $-kappa$ and $|kappa$, where $kappa approx #num(KAP)$ is the root of $kappa^3 = 1 - kappa$.] <thm-plastic>
#lean("cube_golden_iff", "plastic_exists_unique", "kappa_exists_unique")

This parallels the real case: $phi^2 = phi + 1$ on the positive side and $|psi|^2 = 1 - |psi|$ on the negative side.

#figure(
  grid(columns: 3, column-gutter: 0.6em, align: center + bottom,
    labelled[real line: $x^2 = x + 1$][#box(width: 135pt, height: 120pt, {
      place(top + left, dy: 60pt, line(start: (5pt, 0pt), end: (130pt, 0pt), stroke: 1.2pt + luma(60)))
      for (x, lab, c) in ((PHI, $phi$, COL.at(0)), (-(PHI - 1), $psi$, COL.at(1)), (0, $0$, black)) {
        let px = 67 + x * 36
        place(top + left, dx: px * 1pt - 3pt, dy: 57pt, circle(radius: 3pt, fill: c))
        place(top + left, dx: px * 1pt - 7pt, dy: 65pt, text(size: 10pt, fill: c, lab))
      }
    })],
    labelled[tripod: $x^2 = x cm 1$ and $1 se phi$][#doodle(size: 135, unit: 36, reach: 1, pts: (
      (armxy(0, PHI), $phi$, COL.at(0)), (armxy(1, PHI - 1), $psi$, COL.at(1).lighten(40%)), (armxy(2, PHI - 1), $psi$, COL.at(2).lighten(40%))))],
    labelled[tripod: $x^3 = x cm 1$][#doodle(size: 135, unit: 40, reach: 1, pts: (
      (armxy(0, RHO), $rho$, COL.at(0)), (armxy(1, KAP), $-kappa$, COL.at(1)), (armxy(2, KAP), $|kappa$, COL.at(2))))],
  ),
  caption: [Left: the golden equation has a root on each side of $0$. Middle: on the tripod it has only $phi$; the pale points are the two values of $1 se phi$. Right: the cubic equation has one root on every ray.],
)

The sequence belonging to $x^3 = x + 1$ is Padovan's, $x_(n + 3) = x_(n + 1) + x_n$: $1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, dots$. On the tripod the powers of each of the three roots satisfy $x_(n + 3) = x_(n + 1) cm x_n$, by the same argument as for $phi$. #lean("geom_of_root") The powers of $-kappa$ visit $-$, $|$, $+$ in turn while shrinking; they are the triaxial counterpart of $psi^n$.

#figure(
  grid(columns: 3, column-gutter: 0.6em, align: center + bottom,
    labelled[$rho^n$ grows on $+$][#walk(range(5).map(n => (0, calc.pow(RHO, n))), 1, COL.at(0), size: 140, unit: 32, reach: 2, maxr: 3.2)],
    labelled[$(-kappa)^n$ turns one way][#walk(range(12).map(n => (calc.rem(n, 3), calc.pow(KAP, n))), 1, luma(110), size: 140, unit: 50)],
    labelled[$(|kappa)^n$ turns the other][#walk(range(12).map(n => (calc.rem(2 * n, 3), calc.pow(KAP, n))), 1, luma(110), size: 140, unit: 50)],
  ),
  caption: [The three solutions of $x_(n + 3) = x_(n + 1) cm x_n$ that are powers, one per ray.],
)

== Any number of rays

#proposition[On a hedgehog with $N$ rays, with signs in $ZZ_N$ and fusion defined as before, $x^N = x cm +1$ has exactly one root on every ray: the magnitude $r > 1$ with $r^N = r + 1$ on the $+$ ray, and the magnitude $k < 1$ with $k^N = 1 - k$ on every other ray.] <prop-n-arms>

#proof[Every $N$-th power has sign $+$, so $x cm +1$ must lie on the $+$ ray. On the $+$ ray the equation reads $m^N = m + 1$, which has one positive solution because $m^N - m - 1$ is negative on $(0, 1]$ and increasing on $[1, infinity)$. On another ray $x$ must lose the tug of war against $+1$, so $m < 1$ and $m^N = 1 - m$, which has one solution in $(0, 1)$ because the left side increases and the right side decreases.]

#{
  let bis(f, lo, hi) = { let (a, b) = (lo, hi); for i in range(60) { let c = (a + b) / 2; if f(a) * f(c) <= 0 { b = c } else { a = c } }; a }
  align(center, text(size: 0.9em, table(columns: 4, inset: 5pt, align: center,
    table.header([*rays* $N$], [*root on* $+$], [*root on the other rays*], [*remark*]),
    ..((2, [$phi$ and $|psi|$]), (3, [$rho$ and $kappa$]), (4, []), (5, []), (9, [nine signs])).map(((n, name)) => (
      [$#n$], [$#num(bis(m => calc.pow(m, n) - m - 1, 1, 2), d: 6)$], [$#num(bis(m => calc.pow(m, n) + m - 1, 0, 1), d: 6)$], name)).flatten(),
  )))
}

The roots on $+$ are in the OEIS @oeis for $N = 3, 4, 5, 9$ (A060006, A060007, A160155, A230162), as is $kappa$ (A263719). The roots on the other rays for $N = 4, 5, 9$ ($0.724492$, $0.754878$, $0.824301$) were not found there in December 2026. With nine signs, the golden and plastic equations have no roots on the new rays, because the signs do not match; $x^9 = x cm +1$ reaches all nine.

#openq[*A triaxial Binet formula for Padovan.* Over $RR$, the Padovan numbers are $a rho^n + b alpha^n + overline(b) overline(alpha)^n$, where $alpha, overline(alpha)$ are the complex roots of $x^3 = x + 1$. On the tripod the other roots are $-kappa$ and $|kappa$. Can the Padovan numbers be written in terms of $rho^n$, $(-kappa)^n$ and $(|kappa)^n$ using combination and separation? Since combination is not associative, the order of combining matters.]

// =====================================================================================================
= The flat exponential <flatexp>

@thm-no-hom rules out an exponential that turns combination into fusion. The exponential _series_ can still be summed, using the flat sum of @flat. This was done by Olivia Maxwell @olivia and is also in the archived book @book.

#definition[For $z in T$, $E(z) = flatsum(+1, z, z^2 slash 2!, z^3 slash 3!, dots)$. Here $z^n slash n!$ is $z^n$ with its magnitude divided by $n!$, and the ray totals of @def-flat are the (convergent) sums of the magnitudes of the terms on each ray.]

On the $+$ ray every term is positive and $E(+r) = +e^r$. On another ray the terms cycle through all three rays and largely cancel.

#theorem(name: [The damped wave @olivia @book])[
  Let $r >= 0$ and $theta = sqrt(3) r slash 2$. The ray totals of the series for $|r$ are
  $
  c_k(r) = 1/3 (e^r + 2 e^(-r slash 2) cos(theta - 2 pi k slash 3)), quad k = 0, 1, 2,
  $
  on the rays $+$, $|$, $-$ respectively. Consequently $E(|r) = 0$ exactly when $r = r_m = 2 pi (2m + 1) slash (3 sqrt(3))$ for $m = 0, 1, 2, dots$, that is $r approx 1.2092, 3.6276, 6.0460, dots$; between consecutive zeros $E(|r)$ lies on one ray, in the cyclic order $+, |, -, +, dots$; and its magnitude is at most $e^(-r slash 2)$.
] <thm-wave>

#proof[The term $(|r)^n slash n!$ has sign $2n$ modulo $3$, so the terms with $n equiv 0, 1, 2$ (mod $3$) lie on the rays $+$, $|$, $-$ respectively. The formula is the standard multisection of the exponential series with the cube roots of unity. The common term $e^r slash 3$ cancels in the flat sum, which therefore depends only on the three numbers $cos(theta - 2 pi k slash 3)$: the winner is the largest, by its lead over the middle one. Two of the three cosines tie for largest exactly when $theta$ is an odd multiple of $pi slash 3$, which gives $r_m$. The lead of the largest of three cosines spaced by $2 pi slash 3$ over the middle one is at most $3 slash 2$ (when the largest is $1$ and the other two are $-1 slash 2$), so the magnitude is at most $2 slash 3 dot 3 slash 2 dot e^(-r slash 2) = e^(-r slash 2)$.]

#figure(
  plot((
    (r => Fk(0, r) * 1.5 * calc.exp(r / 2) - calc.exp(r) * 0.5 * calc.exp(r / 2), COL.at(0)),
    (r => Fk(1, r) * 1.5 * calc.exp(r / 2) - calc.exp(r) * 0.5 * calc.exp(r / 2), COL.at(2)),
    (r => Fk(2, r) * 1.5 * calc.exp(r / 2) - calc.exp(r) * 0.5 * calc.exp(r / 2), COL.at(1)),
  ), 0, 8, -1.2, 1.2, w: 360, h: 130),
  caption: [The three ray totals of $E(|r)$ after removing the common part $e^r slash 3$ and rescaling by $3 e^(r slash 2) slash 2$: the curves are $cos(theta - 2 pi k slash 3)$ for the rays $+$ (red), $|$ (green) and $-$ (blue). The flat sum is the lead of the top curve over the middle one; it is $0$ where the top two cross.],
)

The magnitude of $E(z)$ off the $+$ ray never exceeds $e^(-2 pi slash (3 sqrt(3))) approx 0.298436$, attained at $r = 4 pi slash (3 sqrt(3))$ on the ray $|$ (computed; this is the bound of @thm-wave, attained at $theta = 2 pi slash 3$). In particular $E$ never takes the values $-1$ or $|1$, so it has no inverse on the whole tripod. There is no contradiction with @thm-no-hom: $E(x cm y) eq.not E(x) fu E(y)$ in general. In the planar system $E$ is the planar exponential followed by a projection onto the tripod (`planar.typ`).

// =====================================================================================================
= Sign tables <tables>

Every binary operation on signs is a $3 times 3$ table, with column $a$, row $b$, and entry in $ZZ_3$. Leon observed that such tables can themselves be added, entry by entry, and that sums of the basic tables have meanings @leontables. Adding two tables entry by entry is fusing their results. We write
$
F = a + b, quad D = a - b, quad P = a b
$
for the fusion table, the diffusion table, and the power table (the sign of $a^n$ with $n = b$). Applying the mirror to every entry of a table multiplies it by $2 = -1$; we call the result the table's mirror image.

== Table equations

#teq((ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$=$], (ntab((a, b) => 2 * (a + b)), [$2F$: sign of $(a fu b)^2$]))
#v(0.3em)
#teq((ntab((a, b) => 2 * (a + b)), [$2F$]), [$=$], (ntab((a, b) => 2 * a), [$F + D = 2a$]), [$+$], (ntab((a, b) => 2 * b), [$F - D = 2b$]))

The table $2F$ is the sign of $(a fu b)^2 = a^2 fu b^2$. It splits as $F + D$, the sign of $(a fu b) fu (a fi b) = a^2$, which depends only on the column, plus $F - D$, the sign of $b^2$, which depends only on the row. Since squaring exchanges $-$ and $|$, $2F$ is the mirror image of $F$: the sign of $(a fu b)^2$ is the sign of $overline(a fu b)$. #lean("table_add", "table_sub")

#teq((ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$=$], (ntab((a, b) => 0), [$3F = 0$]))
#v(0.3em)
#teq((ntab((a, b) => a - b), [$D$]), [$+$], (ntab((a, b) => b - a), [$D^T$]), [$=$], (ntab((a, b) => 0), [$0$]), [#h(1.5em)], (ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a * b), [$P$]), [$+ 1 =$], (ntab((a, b) => (a + 1) * (b + 1)), [$P$ shifted]))

The last identity is $(a + b) + a b + 1 = (a + 1)(b + 1)$. #lean("table_fu_pow", "table_transpose")

== Multiples of tables

Adding $F$ to itself $n$ times gives $n F$, the sign table of $(a fu b)^n$, which repeats with period $3$.

#align(center, grid(columns: 5, column-gutter: 0.8em,
  ..range(5).map(n => labelled[$#n F$][#grid3((a, b) => n * (a + b), cs: 18pt)]),
))

Adding the power table $P$ to itself $k$ times gives the sign of $(a^n)^k = a^(k n)$. #lean("table_pow_add") So $2P$ is the mirror image of $P$, $3P$ is constantly $+$, and $P$ is symmetric, because the sign of $a^n$ is $n sg_a$.

#align(center, grid(columns: 3, column-gutter: 1.2em,
  ..range(1, 4).map(k => labelled[#if k == 1 [$P$: sign of $a^n$] else [$#k P$]][#table(
    columns: (19pt,) * 4, rows: (19pt,) * 4, align: center + horizon, inset: 1pt,
    [], ..range(3).map(n => [$#n$]),
    ..range(3).map(sa => ([#signs.at(sa)],) + range(3).map(n => signcell(mod3(k * n * sa)))).flatten(),
  )]),
))

With nine signs the power table has $81$ entries. Three copies send every entry to the original rays (cubes of nine-sign numbers lie on the original rays, #lean("cube_on_axes")), and nine copies make every entry $+$. Similarly, three copies of the nine-sign fusion table are the $3 times 3$ fusion table repeated in a $3 times 3$ pattern, which is the inclusion $ZZ_3 -> ZZ_9$ read backwards.

#align(center, grid(columns: 2, column-gutter: 2em, align: bottom,
  labelled[$F$ with nine signs][#text(size: 6pt, table(columns: (11pt,) * 9, rows: 11pt, inset: 0pt, align: center + horizon, stroke: 0.3pt + luma(200),
    ..range(9).map(b => range(9).map(a => table.cell(fill: ninecol(mod9(a + b)).lighten(55%))[])).flatten()))],
  labelled[$3F$: the $3 times 3$ table, tiled][#text(size: 6pt, table(columns: (11pt,) * 9, rows: 11pt, inset: 0pt, align: center + horizon, stroke: 0.3pt + luma(200),
    ..range(9).map(b => range(9).map(a => table.cell(fill: tint.at(mod3(a + b)))[#signs.at(mod3(a + b))])).flatten()))],
))

== Fibonacci and Pascal

Tables can be added, so they can follow the Fibonacci recursion. Starting from $X_0 = D$ and $X_1 = F$ with $X_(n + 2) = X_(n + 1) + X_n$, the sequence has period $8$, and $X_4$ is the mirror image of $X_0$:

#{
  let fm = (1, 0, 1, 1, 2, 0, 2, 2, 1, 0)   // Fibonacci mod 3 from F_(-1)
  align(center, grid(columns: 9, column-gutter: 0.4em,
    ..range(9).map(n => labelled[$X_#n$][#grid3((a, b) => fm.at(n) * (a - b) + fm.at(n + 1) * (a + b), cs: 13pt)])))
}

The tables $X_2 = F + D$ and $X_7 = F - D$ are the two halves of $2F$ above. For any two starting tables, four steps multiply every entry by $2$, which is the mirror. #lean("tstep", "fib_tables_mirror") With nine signs the mirror appears after twelve steps and the period is twenty-four. #lean("fib_tables_mirror_nine") These periods are those of the Fibonacci numbers modulo $3$ and modulo $9$.

A Pascal triangle built by fusion, with $a$ at the top, $+1$ outside, and each entry the fusion of the two above it, has $a^(binom(n, k))$ in row $n$, place $k$. #lean("fpas", "fpas_eq_zpow") For $a = -2$ the signs form Pascal's triangle modulo $3$, a three-coloured Sierpiński triangle.

#figure(
  {
    let N = 27
    let w = 6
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
  caption: [Pascal's triangle by fusion from $-2$, $27$ rows ($+$ pale, $-$ blue, $|$ green). The middle copy in the bottom third is the mirror image of the top third, because it is multiplied by $binom(2, 1) = 2$.],
)

== Where brackets matter, for unit numbers

Combining three numbers of magnitude $1$ both ways round, the brackets matter for exactly $6$ of the $27$ sign choices, those with three different signs, in agreement with @thm-middle. #lean("unit_assoc_iff", "unit_same", "unit_diff", "two_one")

#align(center, grid(columns: 3, column-gutter: 1.2em,
  ..range(3).map(u => labelled[third term $#signs.at(u) 1$][#table(
    columns: (19pt,) * 4, rows: (19pt,) * 4, align: center + horizon, inset: 1pt,
    [], ..range(3).map(sa => [$#signs.at(sa)$]),
    ..range(3).map(t => ([$#signs.at(t)$],) + range(3).map(sa => {
      let ok = tcm(tcm((sa, 1.0), (t, 1.0)), (u, 1.0)) == tcm((sa, 1.0), tcm((t, 1.0), (u, 1.0)))
      if ok { text(fill: rgb("#12A150"))[✓] } else { table.cell(fill: rgb("#FBE3D6"))[#text(fill: rgb("#D9822B"))[✗]] }
    })).flatten(),
  )]),
))

There are $3^9 = 19683$ sign tables, and every one is a polynomial in $a$ and $b$ over $FF_3$; for instance the table "are the signs equal?" is $1 - (a - b)^2$. #lean("table_same_poly") The fusion table is a Latin square: $a fu x = c$ has exactly one solution.

== Many signs

With $N$ signs the power table has entry $n a mod N$ in row $n$ and column $a$. Drawing each sign as a colour that goes once round the colour wheel as the sign goes once round $ZZ_N$ (red for $+$, then green, then blue) gives the following pictures for $N = 3, 9, 27, 81, 243$. They were drawn with `tools/sign_tables.py`; the animation `figures/tables/power-tower.gif` runs through every $N$ from $3$ to $81$.

#let tfig(name, w: 100%) = image("figures/tables/" + name, width: w, scaling: "pixelated")
#align(center, grid(columns: 5, column-gutter: 0.4em,
  ..((3, [$3$]), (9, [$9$]), (27, [$27$]), (81, [$81$]), (243, [$243$])).map(((n, lab)) =>
    labelled(lab, tfig("power-" + str(n) + ".png", w: 72pt)))))

The following features are visible and easily explained.

- Row $0$ and column $0$ are all $+$; row $n$ goes $n$ times round the colour wheel.
- Row $N - n$ is the mirror image of row $n$, since $-n a$ is the mirror of $n a$ (with $N$ signs the mirror is $sg |-> -sg$). With the symmetry $n a = a n$ this gives the picture a four-fold symmetry.
- Near $n = N slash 2$ neighbouring entries differ by almost half a turn, which produces a checkerboard. Half a turn is never a sign when $N$ is a power of $3$ (@sec-prufer), so the checkerboard drifts slowly, producing rings.
- The rings are level sets of $n a$ modulo $N$, which are families of hyperbolas $n a = c + j N$.
- Rows divisible by $3$ use only a third of the colours. At $N = 81$, rows $27$ and $54$ use only the three original signs. Every row not divisible by $3$ uses each colour exactly once.

Adding the power table to itself $k$ times replaces row $n$ by row $k n$, so the picture becomes a $k times k$ grid of near-copies. For $k = 3$ and $N = 81$ the copies are exact: $3 n a$ modulo $81$ is $n a$ modulo $27$, so $3P$ with $81$ signs is the $27$-sign table, tiled.

#figure(tfig("tiling.png", w: 70%), caption: [Three copies of the $81$-sign power table are the $27$-sign table, tiled (`figures/tables/tiling.typ`).])

#align(center, grid(columns: 4, column-gutter: 0.5em,
  labelled([$P$, $81$ signs], tfig("power-81.png", w: 80pt)),
  labelled([$2 P$], tfig("power-81-times-2.png", w: 80pt)),
  labelled([$3 P$: exact copies], tfig("power-81-times-3.png", w: 80pt)),
  labelled([$4 P$], tfig("power-81-times-4.png", w: 80pt)),
))

Dividing the exponent instead takes roots. For $3 divides.not n$ every sign has exactly one $n$-th root, with sign $n^(-1) a$ where $n n^(-1) equiv 1$ modulo $81$. The root table is therefore the power table with its rows permuted by $n |-> n^(-1)$. Multiplying the exponent keeps neighbouring rows together; inverting it separates them, and the rings disappear.

#align(center, grid(columns: 2, column-gutter: 1em,
  labelled([powers $a^n$, the $54$ rows with $3 divides.not n$], tfig("powers-81-units.png", w: 140pt)),
  labelled([roots $a^(1 slash n)$, the same rows], tfig("roots-81.png", w: 140pt)),
))

// =====================================================================================================
#part("III", [Other magnitudes], [The dyadic rationals, surreal magnitudes, and three-player games.])

= Halves and thirds <surreal>

A triaxial number has a sign and a magnitude, and the two can be changed independently. Part II enlarged the signs. This part enlarges the magnitudes, following a suggestion of Leon's: the dyadic rationals $k slash 2^n$ resemble the tower of signs $k slash 3^n$, and the dyadic rationals are where the surreal numbers begin.

== Two different twos

The real line has its own tower of signs. Its two signs are half a turn apart; adjoining $i$ adds the quarter turns, $sqrt(i)$ the eighths, and so on. The union is the group of turns $k slash 2^n$, the Prüfer $2$-group. The triaxial tower is the group of turns $k slash 3^n$ (@sec-prufer). On the side of the signs the correspondence is therefore exact: the dyadic turns belong to the line as the triadic turns belong to the tripod.

The dyadic rationals also appear as magnitudes, in Conway's construction of the surreal numbers @onag @knuth. The surreal numbers are created in stages ("days"): $0$ on day $0$; $plus.minus 1$ on day $1$; $plus.minus 2$ and $plus.minus 1 slash 2$ on day $2$; and in general each new number is the simplest number between two existing neighbours, which for finite days is their midpoint. The numbers created on finite days are exactly the dyadic rationals. Here the $2$ comes from halving.

These are different twos. One counts directions; the other comes from the midpoint. On the real line they coincide, because Conway's construction has two sides, left and right, which correspond to $+$ and $-$. On the tripod they separate:

#align(center, text(size: 0.9em, table(columns: 3, inset: 5pt, align: (left, left, left),
  table.header([], [*real line*], [*tripod*]),
  [new signs arise by], [halving turns: $plus.minus 1, plus.minus i, dots$], [dividing turns by three: $+, -, |, eta, dots$],
  [new magnitudes arise by], [halving: $1, 1 slash 2, 1 slash 4, dots$], [halving: $1, 1 slash 2, 1 slash 4, dots$],
)))

Halving is already central to Part I, since combination is twice the midpoint (@prop-mid). Each ray of the tripod is a copy of the positive half of the line, so its magnitudes arise in the same way as Conway's positive numbers.

== Surreal magnitudes

The definitions and algebraic results of Sections 2 to 6 use only the following operations on magnitudes: addition, subtraction of a smaller magnitude from a larger one, multiplication, division and comparison. They therefore hold for magnitudes taken from any ordered field. The surreal numbers form an ordered field containing the real numbers, infinite numbers such as $omega$, and infinitesimals such as $epsilon = 1 slash omega$ @onag. The _surreal tripod_ consists of $0$ and the pairs of a sign and a positive surreal magnitude. For example
$
+omega cm |1 = +(omega - 1), quad +omega cm |omega = 0, quad -epsilon fu |omega = +1, quad (-omega)^3 = +omega^3,
$
and the middle-weight criterion applies unchanged: $(+omega cm |omega) cm -epsilon = -epsilon$, but $+omega cm (|omega cm -epsilon) = +epsilon$.

More carries over than the field axioms alone would suggest. The surreal numbers are real-closed, so a polynomial that changes sign between two surreal numbers has a root between them; this is all that @prop-n-arms uses, so the golden-type equations still have exactly one root per arm. The surreal numbers also have an exponential and a logarithm @gonshor, so the logarithm $(sg, ln m)$ of @def-lg is defined. What does not carry over automatically are the uniqueness results of @combination and @fusion, which use the completeness of $RR$: over the surreals there are more order-preserving additive maps. Our Lean file fixes the magnitudes as real numbers, so these statements are not formalised.

#proposal[*Two independent parameters.* A system of this kind is determined by a group of signs and an ordered field of magnitudes; combination (twice the midpoint on the hedgehog) and fusion (add signs, multiply magnitudes) make sense for every choice.
#align(center, text(size: 0.95em, table(columns: 3, inset: 4pt, align: (left, left, left),
  table.header([*system*], [*signs*], [*magnitudes*]),
  [the real line], [$ZZ_2$], [$RR$],
  [the triaxial numbers], [$ZZ_3$], [$RR$],
  [with $eta$], [$ZZ_9$], [$RR$],
  [the whole tower], [$ZZ(3^infinity)$], [$RR$],
  [the surreal tripod], [$ZZ_3$], [surreal numbers],
)))]

== Three-player games

Conway's numbers arise from two-player games, of which Hackenbush is the standard example @winningways: a stalk of $n$ edges of one player's colour is worth $n$ or $-n$, and an edge of one colour with an edge of the other on top is worth $1 slash 2$. The project site has a three-player version, and experiments with it (`hackenbush/research/SURREALS.md`) found the following.

- Positions consisting of separate single-coloured stalks behave like the triple $chevron.l a, b, c chevron.r$ of the numbers of red, blue and green edges (the colours of $+$, $-$ and $|$), and adding one edge of each colour changes nothing. Projecting the triple onto the tripod gives the flat sum $flatsum(+a, -b, |c)$.
- A position in which one colour holds up another behaves like a half, as in Conway's theory, only while the third player is absent. With three players the outcome of a sum is not determined by the outcomes of its parts, because one player can decide which of the other two wins.
- What does behave additively is the triple of two-player values obtained by freezing one colour at a time. For separate stalks these three values add to $0$; for stacked positions they do not.

A theory of three-player partizan games with numbers of the form ${L | C | R}$ was developed by Cincotti @cincotti2005 @cincotti2010. It avoids the problem of an ordering by introducing three orders, one for each player, each of which is a total order on the numbers. Outcomes are judged in the worst case for each player, who is assumed to face a coalition of the other two, following Propp @propp. The numbers of day $1$ are $0$ and three new numbers ${0 | | }$, ${ | 0 | }$, ${ | | 0}$, analogous to $+1$, $-1$, $|1$. Cincotti shows that every position of three-player Hackenbush is such a number, and that its outcome class is determined by the three two-player Hackenbush positions obtained by merging two colours into one. Our experiments freeze a colour where Cincotti merges two; both reduce the three-player game to three two-player games.

#openq[*Cincotti's numbers and the tripod.* Cincotti's sum is associative and commutative, while combination is not associative. Is there a natural map from Cincotti's numbers to the tripod, for instance through the three merged two-player values, under which his sum becomes the flat sum? Which triples of pairwise values are realised by finite three-colour Hackenbush positions, and are the numbers born on finite days related to the tripod with dyadic magnitudes?]

// =====================================================================================================
#part("", [Appendices], [The Lean certificate, computed data, and references.])

#counter(heading).update(0)
#set heading(numbering: "A.1")

= The Lean certificate <cert>

#let cert = json("lean/Triaxial.cert.json")

Every statement tagged ✓ Lean, here or in `planar.typ`, is proved in `lean/Triaxial.lean`, and every declaration in that file is cited in one of the two documents or used in the proof of one that is. The check was made by `python tools/triaxial_cert.py`.

#block(stroke: 0.8pt + rgb("#12A150"), inset: 10pt, radius: 3pt, width: 100%, text(size: 0.9em)[
  *Certificate.* File `lean/Triaxial.lean` (SHA-256 #raw(cert.sha256.slice(0, 16))…), checked #cert.date with #cert.lean, Mathlib #raw(cert.mathlib.slice(0, 12)). \
  #cert.theorems theorems and #cert.definitions definitions; #cert.errors errors, #cert.warnings warnings, #cert.sorry uses of `sorry`. \
  Axioms used: #cert.axioms_used.join(", ") #if cert.nonstandard_axioms.len() == 0 [(the three standard axioms of Lean, and no others)]. \
  #cert.results declarations are cited in the two documents; the other #cert.helpers are lemmas used in their proofs.
])

#figure(
  image("lean/Triaxial-map.png", width: 85%),
  caption: [The structure of the Lean file. Each declaration is a point on the circle, grouped by section. A curve joins each result to the earlier results (coloured) or definitions (grey) its proof uses. Drawn by `tools/triaxial_map.py`.],
)

Every declaration by section; cited ones in black, helper lemmas in grey. Statements in words are in `lean/Triaxial.md`.

#{
  set text(size: 0.78em)
  set par(justify: false, first-line-indent: 0em)
  let secs = ()
  for d in cert.decls { if d.section not in secs { secs.push(d.section) } }
  for s in secs {
    block(above: 0.7em, below: 0.25em, text(weight: "bold", s))
    par(cert.decls.filter(d => d.section == s).map(d =>
      if d.role == "result" { raw(d.name) } else { text(fill: luma(130), raw(d.name)) }).join(h(0.6em)))
  }
}

= Computed data <data>

The following counts are for sums of $n$ unit numbers $(sg_1, 1), dots, (sg_n, 1)$ in a fixed order, over all $3^n$ sign sequences and all bracketings (computed by enumeration). The first three sequences did not appear in the OEIS @oeis in December 2026; the last is $ceil(n slash 2)$ for $n <= 8$.

#align(center, text(size: 0.9em, table(columns: 9, inset: 4pt, align: center,
  table.header([$n$], [$1$], [$2$], [$3$], [$4$], [$5$], [$6$], [$7$], [$8$]),
  [sequences for which all bracketings agree], [3], [9], [21], [63], [129], [375], [723], [2007],
  [sequences whose flat sum equals some bracketing], [3], [9], [21], [45], [93], [279], [975], [3543],
  [total number of distinct bracketing values], [3], [9], [33], [99], [375], [1101], [4161], [12027],
  [most distinct values for one sequence], [1], [1], [2], [2], [3], [3], [4], [4],
)))

Constants used in the text, with their OEIS entries where they exist:

#align(center, text(size: 0.9em, table(columns: 3, inset: 4pt, align: (left, left, left),
  table.header([*constant*], [*value*], [*OEIS*]),
  [plastic number $rho$, $rho^3 = rho + 1$], [$1.3247179572$], [A060006],
  [$kappa$, $kappa^3 = 1 - kappa$], [$0.6823278038$], [A263719],
  [first zero of $E(|r)$, $2 pi slash (3 sqrt(3))$], [$1.2091995762$], [A248897],
  [largest value of $E$ off the $+$ ray, $e^(-2 pi slash (3 sqrt(3)))$], [$0.2984360592$], [not found],
  [roots of $k^N = 1 - k$ for $N = 4, 5, 9$], [$0.7244919590, 0.7548776662, 0.8243005632$], [not found],
)))

#heading(numbering: none)[Contributions] <contrib>

This paper is a community effort, and most of its results were found in conversation on the |Pleccation Hub server. Snowval drew the original three-armed number line, and Granderutai runs the server. The people below are credited for specific results, in the order in which those results appear.

#{
  set par(first-line-indent: 0em, hanging-indent: 1.2em)
  set text(size: 0.95em)
  let c(who, what) = [*#who*: #what \ ]
  c[Leppy, wilkal and Kali][the sign table of fusion and its alternatives.]
  c[kurbusmax][the reference write-up of the operations.]
  c[Otoor][the notation and definitions of combination, separation, fusion and diffusion; the step-by-step proof of distributivity (@thm-distrib); the draft @otoor from which this paper grew.]
  c[Ellie][the midpoint description of combination; the middle-weight criterion (@thm-middle); non-expansiveness; the uniqueness of fusion @ellie.]
  c[mcbagz and 360Genius][subtracting the smallest total, which became the flat sum.]
  c[Olivia Maxwell][the flat-sum notation, the bracket gap (@thm-gap), the proof of Mirabelle's theorem given here, the ray-pool method, and the flat exponential @olivia.]
  c[Claud][the three-dimensional pictures of combination, and the observation that the last term combined tends to win @claud.]
  c[Mirabelle][the theorem that no continuous associative addition exists on three rays (@thm-mirabelle) @mirabelle.]
  c[k][assimilation @kassim.]
  c[Nicole][multiplication as turns.]
  c[Zappiks][triplication and branching inverses.]
  c[BravoReturns and luna][the cube roots $eta$ and $mu$ of $-1$, and their powers @bravo.]
  c[Leon][sign tables and table equations @leontables; editing this paper.]
}

The Lean formalisation (@cert), the computations in @data and much of the drafting were done by Leon with Claude (Anthropic). Errors are the editor's; corrections are welcome on the server or as issues on the repository.

#bibliography("triaxial.bib", title: [References], style: "ieee")
