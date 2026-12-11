// =====================================================================================================
//  Triaxial arithmetic: numbers with three signs.  A community paper of the |Pleccation Hub.
//
//  Every #lean(...) / #leanfor(...) names declarations proved in lean/Triaxial.lean; tools/triaxial_cert.py
//  checks the citations both ways and writes the certificate printed in Appendix A. #leanfor marks the
//  statement just above it (the theorem gets a dagger); #lean marks the sentence it sits in. Tables, numbers
//  and pictures are computed from the definitions when the document compiles. References: triaxial.bib.
//  The plane has its own sketch: planar.typ.
//
//  Compile:  typst compile triaxial.typ
// =====================================================================================================

#import "triaxial-lib.typ": *

// ---------------------------------------------------------------------------------------------- page
#set document(title: "Triaxial arithmetic", author: "The |Pleccation Hub community")
#set page(paper: "a4", margin: (x: 2.5cm, top: 2.6cm, bottom: 2.7cm), numbering: "1", number-align: center)
#set text(size: 11pt, lang: "en")
#set par(justify: true, leading: 0.64em, first-line-indent: 1.2em, spacing: 0.8em)
#set enum(indent: 1em, spacing: 0.9em)
#set list(indent: 1em, spacing: 0.8em)
#set heading(numbering: "1.1")
#set footnote.entry(separator: line(length: 25%, stroke: 0.5pt))
#set table(stroke: 0.5pt + luma(150))
#set math.equation(numbering: none)
#show figure.caption: set text(size: 0.9em)
#show figure: set block(breakable: false, above: 1.3em, below: 1.3em)
#show table: it => block(breakable: false, it)
#show heading: set block(above: 1.6em, below: 0.85em, sticky: true)
#show heading.where(level: 1): set text(size: 1.25em)
#show heading.where(level: 2): set text(size: 1.05em)
#show heading.where(level: 1): it => {
  counter(figure.where(kind: "thm")).update(0)
  counter(figure.where(kind: "question")).update(0)
  it
}
#show link: set text(fill: rgb("#1F4FBF"))
#show ref: set text(fill: rgb("#1F4FBF"))

// ------------------------------------------------------------------------------------ Lean citations
// A statement checked in Lean carries a dagger, linked to the index of formalised statements (Appendix A).
// #leanfor(...) follows a theorem-like statement and marks it; #lean(...) marks the sentence it sits in.
#let lean(..names) = [#metadata((names: names.pos(), inline: true)) <leanmark>#link(<lean-index>, super(text(fill: luma(70), sym.dagger)))]
#let leanfor(..names) = [#metadata((names: names.pos(), inline: false)) <leanmark>]
#let pos-before(a, b) = a.page < b.page or (a.page == b.page and a.y < b.y)

// ---------------------------------------------------------------------- theorem-like environments
// One counter for theorems, lemmas, propositions, corollaries and definitions, numbered by section.
#let in-appendix = state("in-appendix", false)
#let thm-numbering(n) = context numbering(if in-appendix.get() { "A.1" } else { "1.1" }, counter(heading).get().first(), n)
#let formalised(fig) = {
  // the first #leanfor after this statement and before the next one marks it as checked in Lean
  let me = fig.location()
  let marks = query(selector(<leanmark>).after(me)).filter(m => not m.value.inline)
  if marks.len() == 0 { return false }
  let nxt = query(figure.where(kind: "thm").after(me)).filter(f => f.location() != me)
  nxt.len() == 0 or pos-before(marks.first().location().position(), nxt.first().location().position())
}
#show figure.where(kind: "thm"): it => block(width: 100%, above: 1.15em, below: 1.15em, breakable: false, align(left, {
  strong[#it.supplement #it.counter.display(thm-numbering)]
  if it.caption != none [ (#it.caption.body)]
  context if formalised(it) { link(<lean-index>, super(text(fill: luma(70), sym.dagger))) }
  strong[.]
  h(0.4em)
  it.body
}))
// A reference to a theorem-like figure: compute its number where the figure is, not where the reference is.
#show ref: it => {
  let el = it.element
  if el != none and el.func() == figure and (el.kind == "thm" or el.kind == "question") {
    let loc = el.location()
    let sec = counter(heading).at(loc).first()
    let n = counter(figure.where(kind: el.kind)).at(loc).first()
    link(loc, [#el.supplement #numbering(if in-appendix.at(loc) { "A.1" } else { "1.1" }, sec, n)])
  } else { it }
}
#let env(kind, body, name: none, upright: false) = figure(kind: "thm", supplement: kind, numbering: thm-numbering,
  caption: if name == none { none } else { name }, outlined: false,
  if upright { body } else { emph(body) })
#let theorem(name: none, body) = env([Theorem], body, name: name)
#let lemma(name: none, body) = env([Lemma], body, name: name)
#let proposition(name: none, body) = env([Proposition], body, name: name)
#let corollary(name: none, body) = env([Corollary], body, name: name)
#let conjecture(name: none, body) = env([Conjecture], body, name: name)
#let definition(name: none, body) = env([Definition], body, name: name, upright: true)
#let remark(body, name: none) = block(width: 100%, above: 1em, below: 1em)[_Remark#if name != none [ (#name)]._ #body]
#let example(body) = block(width: 100%, above: 0.9em, below: 0.9em)[_Example._ #body]
#let proof(body, of: none) = block(width: 100%, above: 0.8em, below: 1.1em,
  [_Proof#if of != none [ of #of]._ #body #h(1fr) $square$])
// one case of a proof, set off on its own line
#let case(title, body) = block(width: 100%, above: 0.75em, below: 0.75em, inset: (left: 1em), {
  set par(justify: false)
  [_#title._#h(0.45em)#body]
})
// open questions are numbered by section and can be referenced
#let question(body, name: none) = figure(kind: "question", supplement: [Question], outlined: false,
  numbering: n => context numbering("1.1", counter(heading).get().first(), n),
  caption: name, body)
#show figure.where(kind: "question"): it => block(width: 100%, above: 1.1em, below: 1.1em, breakable: false, inset: (left: 1em), stroke: (left: 0.6pt + luma(150)), align(left, {
  strong[#it.supplement #it.counter.display(n => context numbering("1.1", counter(heading).get().first(), n))]
  if it.caption != none [ (#it.caption.body)]
  strong[.]
  h(0.4em)
  it.body
}))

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
  text(size: 9.5pt, fill: luma(90))[Edited by Leon, from work by Otoor, Elisia, Bravodius, Leppy, Olivia Maxwell, k, Mirabelle, luna, maya, Lepanem, Benhide, Choco, Onzé, Vandell, Bivec2860 and others \ December 2026]
})
#v(1em)
#block(inset: (x: 2.2em))[
  #set par(first-line-indent: 0em)
  #text(size: 10pt)[
    *Abstract.* A real number has one of two signs. We study an arithmetic with three. A _triaxial number_ is $0$ or a pair consisting of a sign in $ZZ_3$ and a positive real magnitude; geometrically, it is a point on one of three rays meeting at the origin. Addition, called _combination_, extends the real rule for adding numbers of opposite sign: the larger magnitude prevails, reduced by the smaller. Multiplication, called _fusion_, adds signs and multiplies magnitudes. Combination is commutative with identity $0$, but every nonzero number has exactly two opposites, and associativity fails; we prove that $(a cm b) cm c = a cm (b cm c)$ for numbers on three different rays exactly when the middle magnitude is at least the sum of the other two, and that no continuous associative addition on three rays exists. Fusion makes the nonzero numbers a group isomorphic to $ZZ_3 times RR$ and distributes over combination, and the only automorphism besides the identity is the _mirror_ that exchanges two of the signs. No non-constant map turns combination into a group operation, so there is no exponential function; exponents are instead pairs in $ZZ_3 times RR$. We then adjoin cube roots of $-1$, which leads to the Prüfer $3$-group, show that the symmetries of the resulting tower of signs are the Galois groups of the cyclotomic fields, on which the primes act as Frobenius elements, describe the golden and plastic numbers, sum the exponential series in an order-independent way, study the arithmetic of sign tables, and replace the real magnitudes by surreal numbers. Most results are formally verified in Lean 4.
  ]
]
#v(0.5em)
#outline(depth: 1, title: [Contents]) <contents>

// =====================================================================================================
= Introduction <intro>

Every nonzero real number has a sign and a magnitude, and the rule of signs says that the signs multiply like the group ${plus.minus 1} tilde.equiv ZZ_2$. This paper studies what happens when there are three signs instead of two. The question was raised on the |Pleccation Hub Discord server on 1 December 2026, when a participant drew a number line with a third arm, marked $|$, alongside the familiar $+$ and $-$. The mathematics recorded here was developed by the server's community in the days that followed; our aim is to state it precisely, to prove it, and to organise it.

Two principles guide the construction. First, as on the real line, every nonzero number has a sign and a magnitude. Geometrically, it lies on one of three rays meeting at $0$, which we draw as a tripod (@fig-tripod). Second, the arithmetic operations are to be defined from signs and magnitudes alone, following the real case as closely as possible.

#figure(
  doodle(unit: 21, reach: 4, pts: (
    (armxy(0, 3), $+3$, COL.at(0)), (armxy(1, 2), $-2$, COL.at(1)), (armxy(2, 4), $|4$, COL.at(2)), ((0, 0), $0$, black),
  ), segs: (((0, 0), armxy(0, 3), 3pt + COL.at(0).lighten(50%)), ((0, 0), armxy(1, 2), 3pt + COL.at(1).lighten(50%)))),
  caption: [The tripod: three rays meeting at $0$, one for each sign. The distance from $+3$ to $-2$ is $5$, because a path from one ray to another passes through $0$.],
) <fig-tripod>

*Addition.* On the real line, two numbers of the same sign are added by adding their magnitudes, and two numbers of opposite signs by subtracting the smaller magnitude from the larger and keeping the sign of the larger. The second rule makes sense for any two different signs, and with three signs it defines the addition studied here, called _combination_ and written $cm$. For example, $+5 cm |7 = |2$. A consequence follows at once. Both $+1 cm -1$ and $+1 cm |1$ equal $0$, so the number $+1$ has two opposites. In an associative operation with an identity, inverses are unique; hence combination is not associative. Much of Part I is devoted to the question of exactly when brackets matter, and to an order-independent substitute, the _flat sum_. We also show that the failure of associativity is not an artefact of our definition: no continuous associative addition on three rays exists (@thm-mirabelle).

*Multiplication.* On the real line the sign of a product is the product of the signs. With three signs the natural analogue is to identify the signs with $ZZ_3$, to add them, and to multiply magnitudes. This multiplication is called _fusion_ and written $fu$. Then $-1 fu -1 = |1$: the product of two negative numbers is not positive. Fusion is well behaved. The nonzero numbers form an abelian group under it, it distributes over combination, and it is essentially the only multiplication with these properties.

*What follows.* Part I develops this arithmetic: the numbers and their geometry (@tripod), combination (@combination), its inverse, separation (@separation), fusion and the overall algebraic structure (@fusion), and powers, roots and logarithms (@powers). It ends with the absence of an exponential function (@walls). Part II explores consequences, and its common thread is the prime $3$, the only prime that obstructs roots on the tripod. Adjoining cube roots of $-1$ requires nine signs and, continued, the Prüfer $3$-group, whose symmetries are Galois groups and are named by prime numbers (@eta). The golden ratio and the plastic number have triaxial counterparts, and replacing the constant in their equations shows how the plastic magnitudes and the new signs fit together (@constants). The exponential series can be summed in an order-independent way (@flatexp). Operations on signs form an arithmetic of their own, which we call the arithmetic of sign tables (@tables). Part II ends with a summary of which equations over $T$ are solved and which questions remain open (@equations). Part III replaces the real magnitudes by surreal numbers and compares the result with three-player games (@surreal). Part I needs no background beyond the real numbers. Part II uses some number theory, such as fields, Galois groups and prime factorisation; these terms are explained where they first appear.

The system studied here keeps every number on one of the three rays and gives up associativity of addition. The alternative, which allows numbers in the plane between the rays and keeps associativity, is the ring of Eisenstein integers and its relatives; it is sketched separately in `planar.typ`.

== Related work

The same structure with an arbitrary number $s$ of signs, and with magnitudes from an abstract ordered monoid, appears independently as the _multisign algebra_ of Aliaga-Rojas, Landero-Sepúlveda and Inostroza-Ponta @multisign. Their addition agrees with combination; they prove that each nonzero element has exactly $s - 1$ additive inverses and that the nonzero elements under multiplication form $ZZ_s times P^times$. They also discuss the PolySign numbers of von Eitzen and Golden, in which addition is associative and inverses are unique; those correspond to the planar system.

A set of rays glued at one point is called a _hedgehog_ in topology @engelking and a _metric spider_ in probability @basrak; the distance we use is the hedgehog metric, sometimes called the British Rail metric. Surreal numbers and Hackenbush are due to Conway @onag @winningways @knuth, and Cincotti extended partizan games to three players @cincotti2005 @cincotti2010. The Prüfer group is classical @prufer @fuchs, and so is the Galois theory of cyclotomic fields that describes its symmetries @washington.

== Conventions and notation <conventions>

A dagger #super(sym.dagger) after a statement or a sentence indicates that it has been proved in Lean 4 with Mathlib @lean4 @mathlib, in the file `lean/Triaxial.lean`; Appendix A lists the Lean declarations behind each dagger, together with a certificate of the check. Statements without a dagger are proved in the text, or are marked as computed or open.

Results are credited to the people who found them, with references to their write-ups. Most of these are posts and notes on the |Pleccation Hub server; the earlier LaTeX book @book collects many of them and is archived in the project repository. The contributions are summarised at the end of the paper.

The following notation is used throughout; each item is defined where indicated.

#align(center, text(size: 0.9em, table(columns: 3, inset: 4.5pt, align: (center, left, left), stroke: 0.5pt + luma(180),
  table.header([*symbol*], [*meaning*], [*defined in*]),
  [$T$, $T^times$], [the triaxial numbers; the nonzero ones], [@def-num],
  [$sg_x$, $m_x$], [the sign and the magnitude of $x eq.not 0$; $m_0 = 0$], [@def-num],
  [$+3$, $-3$, $|3$], [the numbers $(0, 3)$, $(1, 3)$, $(2, 3)$], [@def-num],
  [$d(x, y)$], [the distance along the tripod], [@def-metric],
  [$overline(x)$], [the mirror of $x$: the signs $-$ and $|$ exchanged], [@def-mirror],
  [$x cm y$], [combination], [@def-cm],
  [$flatsum(x_1, dots, x_n)$], [the flat sum], [@def-flat],
  [$x se y$], [separation: the set of solutions of $y cm z = x$], [@def-se],
  [$x fu y$, $x fi y$], [fusion; diffusion], [@def-fu],
  [$sg x$], [$x$ turned by the sign $sg$, that is $(sg, 1) fu x$], [@def-fu],
  [$x^n$, $x^((k, r))$], [integer powers; exponent pairs], [@prop-zpow, @def-epow],
  [$log x$], [$(sg_x, ln m_x) in ZZ_3 times RR$], [@def-lg],
)))

Proofs are written as numbered steps wherever the argument is a chain of short deductions; each step names the definition or result it uses, so that a reader can check one step at a time. Proofs that consist of a single computation or a picture are written as prose.

Since combination is not associative, brackets are always written out: an expression such as $a cm b cm c$ has no meaning of its own, and the paper does not use one.

// =====================================================================================================
#part("I", [The triaxial numbers], [The numbers and their geometry, the two operations and their inverses, powers and logarithms, and the absence of an exponential function.])

= Numbers on the tripod <tripod>

== Signs and magnitudes

#definition(name: [Triaxial numbers @otoor])[
  A _sign_ is an element of $ZZ_3 = {0, 1, 2}$; the three signs are written $+ = 0$, $- = 1$ and $| = 2$. A _triaxial number_ is either $0$ or a pair $(sg, m)$ consisting of a sign $sg$ and a real _magnitude_ $m > 0$. We write $T$ for the set of triaxial numbers and $T^times = T without {0}$. For $x = (sg, m) in T^times$ we write $sg_x = sg$ and $m_x = m$, and we set $m_0 = 0$. The numbers $(0, 3)$, $(1, 3)$ and $(2, 3)$ are written $+3$, $-3$ and $|3$.
] <def-num>
#leanfor("ANum", "Sign", "pOne", "mOne", "bOne", "size")

The number $0$ has no sign. Two nonzero numbers are equal when their signs and their magnitudes agree. For each sign $sg$ the set ${(sg, m) : m > 0}$ is the _ray_ of $sg$; the community also calls the rays _arms_. We avoid the notation $|x|$ for the magnitude, since $|$ is itself a sign.

#align(center, text(size: 0.9em, table(columns: 4, inset: 5pt, align: center,
  table.header([*sign*], [*element of* $ZZ_3$], [*name*], [*fusion by $(sg, 1)$ turns the tripod by* (@fusion)]),
  table.cell(fill: tint.at(0))[$+$], [$0$], [positive], [nothing],
  table.cell(fill: tint.at(1))[$-$], [$1$], [negative], [one third of a turn],
  table.cell(fill: tint.at(2))[$|$], [$2$], [pleccative], [two thirds of a turn],
)))

Signs are added modulo $3$. A sign is not itself a rotation: $-3$ is negative in the same sense as on the real line, a magnitude $3$ on the ray of $-$. Rotation enters with multiplication. On the real line, multiplying by $-1$ turns the line through half a turn; on the tripod, fusing by $-1$ (@fusion) moves every ray one place round, $+ -> - -> | -> +$, which is a third of a turn. Adding signs in $ZZ_3$ records this.

== Distance

#definition(name: [Hedgehog metric @ellie])[
  For $x, y in T$, let $d(x, y) = abs(m_x - m_y)$ if $x$ and $y$ lie on the same ray or one of them is $0$, and $d(x, y) = m_x + m_y$ otherwise.
] <def-metric>
#leanfor("tdist", "tdist_mk_mk")

This is the length of the shortest path from $x$ to $y$ along the tripod, since a path from one ray to another must pass through $0$. With two rays it is the usual distance on $RR$. The tripod with this metric is a _tree_ in the sense of metric geometry: between any two points there is exactly one path without backtracking, and two such paths that start at the same point share an initial segment and then separate for good. The proof of @prop-nonexp uses this.

== The mirror

Why is $-$ the sign $1$ and $|$ the sign $2$, and not the other way round? The choice is a convention, and both conventions are in use: Otoor's draft @otoor uses this one and the project's website uses the other. The map that translates between them deserves a name, because it will turn out to be the only symmetry of the whole theory (@prop-aut).

#definition(name: [Mirror])[The _mirror_ of $x in T$ is the number $overline(x)$ obtained by exchanging the signs $-$ and $|$: $overline(0) = 0$ and $overline((sg, m)) = (-sg, m)$.] <def-mirror>
#leanfor("mirror")

Geometrically, the mirror reflects the tripod across the ray of $+$. We shall see that it respects every operation of this paper, so that any statement remains true when $-$ and $|$ are exchanged throughout, and a result proved for one of these signs holds for the other. Only $+$ has a distinguished role, as the identity sign for fusion. The situation is that of $i$ and $-i$ in the complex numbers, which cannot be distinguished algebraically; complex conjugation, which exchanges them, plays the role of the mirror, and in @sec-galois we shall see that the mirror _is_ complex conjugation, under the identification of the signs with the cube roots of unity. The mirror reappears as the effect of squaring on signs (@powers) and in the arithmetic of sign tables (@tables).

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
  and $a cm 0 = 0 cm a = a$ for every $a in T$.
] <def-cm>
#leanfor("cm")

On a single ray, combination adds magnitudes. For numbers on two different rays it is the real rule for numbers of opposite sign: the larger magnitude prevails, reduced by the smaller, and equal magnitudes cancel. Informally, the two numbers pull against each other. For example, $+5 cm |7 = |2$ and $|5 cm -2 = |3$.

Combination has a purely geometric description, which is the basis of the Onze-Hong method @ellie. For $x, y in T$ let $"mid"(x, y)$ be the midpoint of the path from $x$ to $y$, and for a point $p$ of the tripod let $2 p$ be the point on the same ray with twice the magnitude.

#proposition(name: [Twice the midpoint])[For all $x, y in T$, $x cm y = 2 "mid"(x, y)$.] <prop-mid>
#leanfor("half", "half_cm_midpoint")

#proof[
  + _Same ray, or one of them is $0$._ The path from $x$ to $y$ stays on one ray, and its midpoint has magnitude $(m_x + m_y) slash 2$ on that ray. Doubling gives magnitude $m_x + m_y$ on that ray, which is $x cm y$ by @def-cm.
  + _Different rays._ The path runs from $x$ to $0$ and on to $y$, and has length $m_x + m_y$. Its midpoint lies at distance $(m_x + m_y) slash 2$ from $x$.
  + If $m_x > m_y$, then $(m_x + m_y) slash 2 < m_x$, so the midpoint has not reached $0$. It lies on the ray of $x$ with magnitude $m_x - (m_x + m_y) slash 2 = (m_x - m_y) slash 2$, and doubling gives $(sg_x, m_x - m_y) = x cm y$.
  + If $m_x < m_y$, the midpoint lies beyond $0$, on the ray of $y$, with magnitude $(m_y - m_x) slash 2$. Doubling gives $(sg_y, m_y - m_x) = x cm y$.
  + If $m_x = m_y$, the midpoint is $0$, and doubling gives $0 = x cm y$.
]

#figure(
  doodle(unit: 13, reach: 7, pts: (
    (armxy(0, 5), $+5$, COL.at(0)), (armxy(2, 7), $|7$, COL.at(2)), (armxy(2, 1), $"mid"$, luma(90)), (armxy(2, 2), $|2$, black),
  ), segs: (((0, 0), armxy(0, 5), 3pt + COL.at(0).lighten(40%)), ((0, 0), armxy(2, 7), 3pt + COL.at(2).lighten(40%)))),
  caption: [The path from $+5$ to $|7$ has length $12$, and its midpoint is $|1$. Hence $+5 cm |7 = |2$.],
)

== Basic properties

#proposition[
  Combination is commutative, and $0$ is its identity. It commutes with scaling: if every magnitude is multiplied by $t > 0$, so is the result. Moreover, $0$ is the only number $e$ such that $a cm e = a$ for even a single nonzero $a$.
] <prop-basic>
#leanfor("cm_comm", "zero_isIdentity", "cm_eq_self", "zero_cm", "cm_zero")

#proof[
  + Commutativity and compatibility with scaling are visible in @def-cm: each case is symmetric in $a$ and $b$, and multiplying both magnitudes by $lambda > 0$ multiplies the result by $lambda$.
  + $0$ is an identity by the last line of @def-cm.
  + For uniqueness, suppose $a cm e = a$ with $a$ and $e$ nonzero.
  + If $e$ lies on the ray of $a$, then $a cm e$ has magnitude $m_a + m_e > m_a$, so $a cm e eq.not a$.
  + If $e$ lies on another ray, then $a cm e$ has magnitude $abs(m_a - m_e) < m_a$ or lies on the ray of $e$, so again $a cm e eq.not a$.
  + Hence a nonzero $e$ is never an identity, even for a single nonzero $a$.
]

#lemma(name: [Two opposites])[Every nonzero number has exactly two opposites: if $a = (sg, m)$, the solutions of $a cm x = 0$ are the two numbers of magnitude $m$ on the other two rays.] <lem-two-opp>
#leanfor("two_opposites")

#proof[
  + $x = 0$ is not a solution, since $a cm 0 = a eq.not 0$.
  + For $x eq.not 0$ on the ray of $a$, the result has magnitude $m + m_x > 0$.
  + For $x eq.not 0$ on another ray, @def-cm gives $0$ exactly when $m_x = m$.
  + So the solutions are the numbers of magnitude $m$ on the two other rays, and there are exactly two.
]

For example, $+1 cm -1 = +1 cm |1 = 0$. This alone rules out associativity.

#proposition[In an associative operation with an identity, every element has at most one inverse. Consequently combination is not associative; for instance,
$
(+1 cm |1) cm -1 = 0 cm -1 = -1, quad "whereas" quad +1 cm (|1 cm -1) = +1 cm 0 = +1.
$] <prop-inv-unique>
#leanfor("inverse_unique", "IsIdentity", "identity_unique", "cm_not_assoc")

#proof[
  + Let $*$ be an associative operation with identity $0$, and suppose $x * y = x * z = 0$ and $y * x = 0$.
  + Then $y = y * 0 = y * (x * z) = (y * x) * z = 0 * z = z$, using the identity, the assumption, associativity, the assumption, and the identity.
  + So in an associative operation with identity, an element has at most one two-sided inverse.
  + Combination is commutative (@prop-basic), so every opposite is two-sided, and $+1$ has the two different opposites $-1$ and $|1$ (@lem-two-opp).
  + Hence combination is not associative. The displayed computation exhibits a failure directly.
]

== Why combination <why-cm>

Any addition on the tripod ought to add magnitudes along each ray, as on the real line. Combination does so, but it is not associative. The two results of this subsection show that this is not a defect of the particular definition. The first, due to Mirabelle @mirabelle, shows that no reasonable addition on three rays is associative; the proof given here is Olivia Maxwell's @olivia. The second, from the Onze-Hong method @ellie, singles out combination among the non-associative ones.

#theorem(name: [Mirabelle's theorem])[
  There is no operation $ast.op$ on $T$ that is continuous for the hedgehog metric, commutative and associative, and adds magnitudes on each ray: $(sg, r) ast.op (sg, s) = (sg, r + s)$ for all $sg$ and all $r, s > 0$.
] <thm-mirabelle>

#proof[
  Suppose that $ast.op$ is such an operation. We derive a contradiction in four steps.

  #case[Step 1: $0$ is an identity][
    + Let $x = (sg, r)$. As $t -> 0$, the number $(sg, t)$ tends to $0$.
    + By continuity, $x ast.op 0 = lim_(t -> 0) (sg, r) ast.op (sg, t) = lim_(t -> 0) (sg, r + t) = x$.
    + In the same way, $0 ast.op 0 = lim_(t -> 0) (sg, t) ast.op (sg, t) = lim_(t -> 0) (sg, 2t) = 0$.
    + By commutativity, $0 ast.op x = x$ as well.
  ]
  #case[Step 2: opposites exist][
    + Let $sg eq.not tau$ be two signs, and put $gamma(t) = (sg, 1 - t) ast.op (tau, t)$ for $t in [0, 1]$, where $(sg, 0)$ and $(tau, 0)$ mean $0$.
    + By Step 1, $gamma(0) = (sg, 1)$ and $gamma(1) = (tau, 1)$, and $gamma$ is continuous.
    + Every path from the ray of $sg$ to the ray of $tau$ passes through $0$, so $gamma(t_0) = 0$ for some $t_0 in (0, 1)$.
    + Thus $(sg, alpha) ast.op (tau, beta) = 0$ with $alpha = 1 - t_0 > 0$ and $beta = t_0 > 0$.
  ]
  #case[Step 3: opposites scale][
    + Let $n >= 1$ and $u = (sg, alpha slash n) ast.op (tau, beta slash n)$.
    + By associativity and commutativity, the product of $n$ copies of $u$ can be rearranged into the product of $n$ copies of $(sg, alpha slash n)$ with $n$ copies of $(tau, beta slash n)$.
    + Since $ast.op$ adds magnitudes on each ray, this product is $(sg, alpha) ast.op (tau, beta) = 0$.
    + If $u$ were nonzero, the product of $n$ copies of $u$ would lie on the ray of $u$ with $n$ times its magnitude, and would not be $0$. Hence $u = 0$.
    + Rearranging a product of $p$ copies of $u$ in the same way gives $(sg, q alpha) ast.op (tau, q beta) = 0$ for every rational $q = p slash n > 0$.
    + By continuity, the same holds for every real $q > 0$.
  ]
  #case[Step 4: a contradiction][
    + Fix $b = (tau, m)$ with $m > 0$, and let $sg'$ be the third sign.
    + By Step 3 with $q = m slash beta$, there is a number $a$ on the ray of $sg$ with $a ast.op b = 0$.
    + Applying Steps 2 and 3 to the signs $tau$ and $sg'$, there is a number $c$ on the ray of $sg'$ with $b ast.op c = 0$.
    + Then $a = a ast.op 0 = a ast.op (b ast.op c) = (a ast.op b) ast.op c = 0 ast.op c = c$.
    + This is impossible, since $a$ and $c$ are nonzero numbers on different rays.
  ]
]

So an addition on the tripod that adds magnitudes along each ray must give up either continuity or associativity. Combination is continuous (indeed, by the next proposition, it does not increase distances), so it must give up associativity. Among the operations that do, it is distinguished by the following property.

#proposition(name: [Non-expansiveness @ellie])[
  Combination does not increase distances: $d(x cm z, y cm z) <= d(x, y)$ for all $x, y, z in T$. Conversely, an operation $ast.op$ on $T$ with identity $0$ that adds magnitudes along each ray and does not increase distances in either argument is combination.
] <prop-nonexp>

#proof[
  #case[The inequality][
    + By @prop-mid, $x cm z = 2 "mid"(x, z)$ and $y cm z = 2 "mid"(y, z)$. Doubling all magnitudes doubles all distances, so it suffices to show that $d("mid"(x, z), "mid"(y, z)) <= d(x, y) slash 2$.
    + The tripod is a tree, so the paths from $z$ to $x$ and from $z$ to $y$ share an initial segment, from $z$ to a point $w$, and are disjoint after $w$.
    + Put $p = d(z, w)$, $u = d(w, x)$ and $v = d(w, y)$. Then $d(x, y) = u + v$. By symmetry we may assume $u >= v$.
    + The midpoint for $x$ lies on the path from $z$ to $x$ at distance $(p + u) slash 2$ from $z$, and the midpoint for $y$ at distance $(p + v) slash 2$. Since $u >= v$, the midpoint for $y$ lies beyond $w$ only if the midpoint for $x$ does.
    + _Neither midpoint lies beyond $w$._ Both lie on the common segment, at distance $(u - v) slash 2$ from each other.
    + _Only the midpoint for $x$ lies beyond $w$._ Then $(p + u) slash 2 > p >= (p + v) slash 2$. The path between the midpoints passes through $w$ and has length $((p + u) slash 2 - p) + (p - (p + v) slash 2) = (u - v) slash 2$.
    + _Both lie beyond $w$._ The path between them passes through $w$ and has length $((p + u) slash 2 - p) + ((p + v) slash 2 - p) = (u + v) slash 2 - p$.
    + In every case the distance is at most $(u + v) slash 2 = d(x, y) slash 2$.
  ]
  #case[The converse][
    + Let $ast.op$ be as stated, let $x$ and $y$ be nonzero numbers on different rays, and put $s = x ast.op y$.
    + Since $0$ is the identity and $ast.op$ does not increase distances in its second argument, $d(x, s) = d(x ast.op 0, x ast.op y) <= d(0, y) = m_y$.
    + In the same way, using the first argument, $d(s, y) = d(x ast.op y, 0 ast.op y) <= d(x, 0) = m_x$.
    + By the triangle inequality, $m_x + m_y = d(x, y) <= d(x, s) + d(s, y) <= m_y + m_x$.
    + So steps 2 and 3 are equalities, and since the tripod is a tree, $s$ lies on the path from $x$ to $y$, at distance $m_y$ from $x$.
    + By the proof of @prop-mid this point is $x cm y$. On a single ray $ast.op$ and combination both add magnitudes, and both have identity $0$. Hence $ast.op$ is combination.
  ]
]

== When brackets matter <assoc>

Brackets never matter on a single ray, where combination is addition of magnitudes. They do not matter on two rays either.

#lemma(name: [One or two rays])[If $a$, $b$ and $c$ lie on at most two rays (or are $0$), then $(a cm b) cm c = a cm (b cm c)$.] <lem-two-rays>
#leanfor("cm_assoc_same_sign", "cm_assoc_two_rays")

#proof[
  + Let the rays be those of $sg$ and $tau$. Define $phi$ on ${0} union {(sg, m)} union {(tau, m)}$ by $phi(sg, m) = m$, $phi(tau, m) = -m$ and $phi(0) = 0$. It is a bijection onto $RR$.
  + Let $x$ and $y$ lie on these two rays. If they lie on the same ray, $x cm y$ adds their magnitudes, and so does $phi(x) + phi(y)$.
  + If they lie on different rays, $x cm y$ keeps the sign of the larger magnitude and reduces it by the smaller (@def-cm). This is the rule for adding a positive and a negative real number, so again $phi(x cm y) = phi(x) + phi(y)$.
  + The combinations $a cm b$ and $b cm c$ also lie on the two rays. So $phi((a cm b) cm c) = phi(a) + phi(b) + phi(c) = phi(a cm (b cm c))$, by associativity of real addition.
  + Since $phi$ is injective, $(a cm b) cm c = a cm (b cm c)$.
]

We shall call $phi$ the _reading_ of the two rays as a real line; it is used repeatedly below. With three rays the answer depends on the magnitudes, and the following criterion was found with the Onze-Hong method @ellie.

#theorem(name: [Middle-weight criterion])[
  Let $a$, $b$, $c$ be nonzero numbers on three different rays, with magnitudes $A$, $B$, $C$. Then $(a cm b) cm c = a cm (b cm c)$ if and only if $B >= A + C$.
] <thm-middle>
#leanfor("assoc_three_rays")

In words: the brackets do not matter exactly when the middle term outweighs the other two together.

#proof[
  Write $sg_a, sg_b, sg_c$ for the three distinct signs, and put $L = (a cm b) cm c$ and $R = a cm (b cm c)$. Each combination below involves at most two rays, so it can be computed with the reading $phi$ of @lem-two-rays. If $B$ is at least both $A$ and $C$, Case 1 or Case 2 applies; if it is less than both, Case 3; otherwise Case 4 or Case 5.

  #case[Case 1: $B >= A + C$][
    + $B > A$ and $B > C$, so $a cm b = (sg_b, B - A)$ and $b cm c = (sg_b, B - C)$.
    + $B - A >= C$, so $L = (sg_b, B - A) cm (sg_c, C) = (sg_b, B - A - C)$, read as $0$ if $B = A + C$.
    + $B - C >= A$, so $R = (sg_a, A) cm (sg_b, B - C) = (sg_b, B - A - C)$.
    + Hence $L = R$.
  ]
  #case[Case 2: $max(A, C) <= B < A + C$][
    + $a cm b$ is $(sg_b, B - A)$, or $0$ if $B = A$. Its magnitude $B - A$ is less than $C$.
    + So $c$ prevails, and $L = (sg_c, C - (B - A)) = (sg_c, A + C - B)$.
    + Symmetrically, $b cm c$ has magnitude $B - C < A$, so $R = (sg_a, A + C - B)$.
    + $L$ and $R$ are nonzero and lie on different rays, so $L eq.not R$.
  ]
  #case[Case 3: $B < A$ and $B < C$][
    + $a cm b = (sg_a, A - B)$ and $b cm c = (sg_c, C - B)$.
    + So $L$ and $R$ are both combinations of numbers on the rays of $a$ and $c$.
    + Reading these two rays as a real line with the ray of $a$ positive, $phi(L) = (A - B) - C$ and $phi(R) = A - (C - B)$.
    + These differ by $2B > 0$, so $L eq.not R$.
  ]
  #case[Case 4: $A <= B < C$][
    + $a cm b$ is $(sg_b, B - A)$ or $0$, of magnitude $B - A < C$, so $L = (sg_c, C - B + A)$.
    + $b cm c = (sg_c, C - B)$, so $R = (sg_a, A) cm (sg_c, C - B)$.
    + Reading the rays of $c$ and $a$ as a real line with the ray of $c$ positive, $phi(L) = C - B + A$ and $phi(R) = C - B - A$.
    + These differ by $2A > 0$, so $L eq.not R$.
  ]
  #case[Case 5: $C <= B < A$][
    + This is Case 4 with $a$ and $c$ exchanged: $R = (sg_a, A - B + C)$.
    + With the ray of $a$ positive, $phi(L) = A - B - C$ and $phi(R) = A - B + C$.
    + These differ by $2C > 0$, so $L eq.not R$.
  ]
  Only Case 1 gives $L = R$, which proves the criterion.
]

The two bracketings are never far apart. It was found numerically with the Onze-Hong method @ellie that $d(L, R) = 2 max(0, min(A, B, C, A + C - B))$, and @thm-gap below gives the corresponding exact statement for the flat sum.

== The flat sum <flat>

Combination adds two numbers. To add three or more without choosing brackets, the community uses the _flat sum_, written with square brackets by Olivia Maxwell and kurbusmax @olivia @book. The idea, due to mcbagz and 360Genius, is to pool the magnitudes on each ray and then let the two largest pools compete.

#definition(name: [Flat sum])[
  Let $x_1, dots, x_n in T$. The _ray totals_ $t_+$, $t_-$, $t_|$ are the sums of the magnitudes of those $x_i$ that lie on each ray. Let $t_1 >= t_2 >= t_3$ be the ray totals in decreasing order, with $t_1$ the total of the ray of $sg$. The _flat sum_ is
  $
  flatsum(x_1, dots, x_n) = cases((sg, t_1 - t_2) & "if" t_1 > t_2, 0 & "if" t_1 = t_2.)
  $
] <def-flat>

Subtracting the smallest total $t_3$ from all three totals does not change the result. The flat sum may therefore be described as follows: first cancel what the three rays have in common, then combine what remains. For example, $flatsum(+10, -2, |5) = +5$, since the totals are $10$, $2$ and $5$.

#proposition[The flat sum does not depend on the order of its terms and ignores terms equal to $0$. On two terms it agrees with combination: $flatsum(x, y) = x cm y$. If all terms lie on at most two rays, it agrees with every bracketing of their combination.] <prop-flat>

#proof[
  + The ray totals of @def-flat depend only on the multiset of nonzero terms. So the flat sum does not depend on the order of the terms and ignores terms equal to $0$.
  + For two terms on different rays the totals are $m_x$, $m_y$ and $0$. The flat sum is the difference of the two magnitudes, on the ray of the larger, or $0$ if they are equal; this is @def-cm.
  + For two terms on the same ray the totals are $m_x + m_y$, $0$ and $0$, and the flat sum is $(sg_x, m_x + m_y) = x cm y$.
  + Suppose that all terms lie on the rays of $sg$ and $tau$, and use the reading $phi$ of @lem-two-rays. The third total is $0$, so the flat sum is $phi^(-1)(t_sg - t_tau) = phi^(-1)(phi(x_1) + dots.c + phi(x_n))$.
  + By @lem-two-rays and its proof, every bracketing of the combination of $x_1, dots, x_n$ is also $phi^(-1)(phi(x_1) + dots.c + phi(x_n))$. So the flat sum agrees with every bracketing.
]

On three rays the flat sum can differ from both bracketings. For the terms $+3$, $|5$, $-4$,
$
(+3 cm |5) cm -4 = -2, quad quad +3 cm (|5 cm -4) = +2, quad quad flatsum(+3, |5, -4) = |1:
$
one answer on each ray. Olivia Maxwell found that the bracketings never stray far from the flat sum @olivia. The bound is in fact an equality.

#theorem(name: [Bracket gap])[
  Let $a$, $b$, $c$ be nonzero numbers on three different rays, and let $C$ be the smallest of their magnitudes. Every bracketing of $a$, $b$, $c$, in any order, lies at distance exactly $C$ from $flatsum(a, b, c)$.
] <thm-gap>

#proof[
  + Relabel the three numbers so that their magnitudes are $A >= B >= C$, on the rays of $sg_a$, $sg_b$, $sg_c$.
  + The ray totals are $A$, $B$, $C$, so the flat sum is $f = (sg_a, A - B)$, or $0$ if $A = B$.
  + A bracketing of three terms in some order combines two of them first and then combines the result with the third. By commutativity it is enough to consider which pair is combined first.

  #case[Case 1: $a$ and $b$ first][
    + $a cm b = f$, and the result is $f cm (sg_c, C)$.
    + If $A - B >= C$, this is $(sg_a, A - B - C)$, at distance $C$ from $f$ along the ray of $a$.
    + If $A - B < C$, it is $(sg_c, C - A + B)$. The path from $f$ to it runs through $0$ and has length $(A - B) + (C - A + B) = C$.
  ]
  #case[Case 2: $b$ and $c$ first][
    + $b cm c$ is $(sg_b, B - C)$, or $0$ if $B = C$.
    + Since $A >= B > B - C$, combining with $a$ gives $(sg_a, A - B + C)$ in both cases.
    + This lies on the ray of $a$, at distance $(A - B + C) - (A - B) = C$ from $f$, whether $f$ lies on that ray or is $0$.
  ]
  #case[Case 3: $a$ and $c$ first][
    + $a cm c$ is $(sg_a, A - C)$, or $0$ if $A = C$.
    + If $A - C >= B$, combining with $(sg_b, B)$ gives $(sg_a, A - C - B)$, at distance $C$ from $f$ along the ray of $a$.
    + If $A - C < B$, it gives $(sg_b, B - A + C)$. The path from $f$ runs through $0$ and has length $(A - B) + (B - A + C) = C$.
  ]
]

It follows that two bracketings are at most $2C$ apart, in agreement with the formula above. The flat sum is not, however, a consensus of the bracketings: for the four terms $+1$, $-1$, $+1$, $|1$, all five bracketings give $0$, whereas $flatsum(+1, -1, +1, |1) = +1$ (by enumeration).

#remark(name: [the largest against the rest])[Leppy proposed another rule for three terms on three rays: the largest magnitude is reduced by the sum of the other two. For example, $+3$, $-2$, $|1$ give $0$, and $+9$, $-1$, $|1$ give $+7$. With ray totals in place of magnitudes the rule applies to any number of terms. It gives $(sg, t_1 - t_2 - t_3)$, or $0$ if $t_1 = t_2 + t_3$, and agrees with combination on two terms. In the notation of the proof above, whenever $A >= B + C$ it equals the bracketings of Cases 1 and 3, which combine the largest term first. Case 2, which combines the two smaller terms first, gives $A - B + C$. The three rules for three terms therefore differ only in how they treat the smallest term. Leppy's rule counts it on the side of the middle term, the bracketing of Case 2 counts it against the middle term, and the flat sum $A - B$ ignores it. The flat sum is the midpoint of the other two.

  #align(center, {
    let u = 26.0
    let (A, B, C) = (7.0, 3.0, 1.5)
    let X(v) = (10 + v * u) * 1pt
    box(width: X(A + 1.2), height: 52pt, {
      place(top + left, line(start: (X(0), 22pt), end: (X(A + 0.8), 22pt), stroke: 1.6pt + COL.at(0)))
      place(top + left, dx: X(0) - 2.5pt, dy: 19.5pt, circle(radius: 2.5pt, fill: black))
      place(top + left, dx: X(0) - 3pt, dy: 28pt, text(size: 8.5pt)[$0$])
      for (v, lab, col, dy) in ((A - B - C, [Leppy], luma(60), -16), (A - B, [flat sum], COL.at(0), -16), (A - B + C, [Case 2], luma(60), -16)) {
        place(top + left, dx: X(v) - 3.4pt, dy: 18.6pt, circle(radius: 3.4pt, fill: col))
        place(top + left, dx: X(v) - 22pt, dy: (22 + dy) * 1pt - 4pt, box(width: 44pt, align(center, text(size: 8pt, lab))))
      }
      for (v, lab) in ((A - B - C, $A - B - C$), (A - B, $A - B$), (A - B + C, $A - B + C$)) {
        place(top + left, dx: X(v) - 25pt, dy: 30pt, box(width: 50pt, align(center, text(size: 8pt, lab))))
      }
      place(top + left, dx: X(A + 0.85), dy: 15pt, text(fill: COL.at(0), size: 12pt, $+$))
    })
  })

  The rule is not defined when $t_1 < t_2 + t_3$, as for $+1$, $-1$, $|1$ or $+3$, $-2$, $|2$. The result would then be a negative real number, which corresponds to no ray. For three independent magnitudes uniform in $(0, 1)$ this happens with probability $1 slash 2$. Where it is defined, the rule depends only on $t_1$ and $t_2 + t_3$. It reads the leading ray as positive and the other two as negative, so it is the real sum in a reading that depends on the terms, as Bivec2860 remarked. These statements were checked on 200,000 random triples (`notes/leppy/top_against_rest.py`).]

Why prefer the flat sum to a fixed bracketing? Claud drew the combination of three numbers on three rays as a picture in three dimensions, colouring each point by the ray of the answer, and observed that the picture is lopsided @claud. The reason is that combining two numbers first leaves only their difference, which tends to be small, so that the number combined last tends to prevail.

#proposition(name: [The last term prevails])[Let $A$, $B$, $C$ be independent and uniformly distributed in $(0, 1)$, and let $a$, $b$, $c$ be numbers with these magnitudes on three different rays. Then $(a cm b) cm c$ lies on the ray of $c$ with probability $2 slash 3$, and $(a cm b) cm c = a cm (b cm c)$ with probability $1 slash 6$.] <prop-last>

#proof[
  + $a cm b$ has magnitude $abs(A - B)$, and lies on the ray of $a$ or of $b$, or is $0$. So $(a cm b) cm c$ lies on the ray of $c$ exactly when $C > abs(A - B)$.
  + For independent uniform $A$ and $B$, the variable $abs(A - B)$ has density $2(1 - t)$ on $(0, 1)$.
  + Since $C$ is uniform and independent of both, $P(C > abs(A - B)) = integral_0^1 2(1 - t)(1 - t) dif t = 2 slash 3$.
  + By @thm-middle, the two bracketings agree exactly when $B >= A + C$.
  + For fixed $B = b$, the pairs $(A, C)$ with $A + C <= b$ form a triangle of area $b^2 slash 2$. So the probability is $integral_0^1 b^2 slash 2 dif b = 1 slash 6$.
]

Both values agree with a simulation of 200,000 random triples. When many numbers on three rays are combined two at a time, the order of combination thus biases the result systematically. The flat sum avoids this bias.

// =====================================================================================================
= Separation <separation>

On the real line, subtraction is defined by solving an equation: $a - b$ is the unique $x$ with $b + x = a$. On the tripod the same equation can have two solutions. The simplest case is $+1 cm x = 0$, which is solved by $x = -1$ and by $x = |1$, because $+1$ has two opposites (@lem-two-opp). There is therefore no single number that deserves the name "$0$ minus $+1$". The definition below keeps every solution, so that _separation_ takes values in sets of numbers @otoor @ellie. As Choco put it on the server, separation is a function from pairs of triaxial numbers to subsets of $T$, not to $T$.

This section answers three questions that come up whenever separation is used: what the set $a se b$ is in each case, which familiar rules of subtraction survive, and how separation is used to solve equations.

#definition(name: [Separation])[For $a, b in T$, let $a se b = {x in T : b cm x = a}$.] <def-se>
#leanfor("se", "mem_se")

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
  In particular, $a se b$ always has one or two elements.
] <thm-se>
#leanfor("se_zero_right", "se_zero_left", "two_opposites", "se_diff", "se_same_gt", "se_self", "se_same_lt", "se_nonempty", "se_ncard_le_two")

#proof[
  We find all $x$ with $b cm x = a$, case by case.

  #case[Case $b = 0$][
    + $0 cm x = x$ for every $x$, since $0$ is the identity of combination (@prop-basic).
    + So $0 cm x = a$ holds exactly for $x = a$, and $a se 0 = {a}$.
  ]
  #case[Case $a = 0 eq.not b$][
    + $b cm x = 0$ says that $x$ is an opposite of $b$.
    + By @lem-two-opp, $b$ has exactly two opposites, the numbers of magnitude $m_b$ on the two rays other than the ray of $b$.
  ]
  From now on $a$ and $b$ are nonzero.
  #case[Case 1: $sg_a eq.not sg_b$][
    + $x = 0$ is not a solution, since $b cm 0 = b eq.not a$.
    + If $x$ lies on the ray of $b$, then $b cm x$ lies on the ray of $b$ (@def-cm), so $b cm x eq.not a$.
    + If $x$ lies on the third ray, then $b cm x$ lies on the ray of $b$ or on the ray of $x$, or is $0$ (@def-cm), so again $b cm x eq.not a$.
    + Hence $x = (sg_a, m)$ for some $m > 0$. Then $b cm x$ lies on the ray of $a$ only if $m > m_b$, and in that case $b cm x = (sg_a, m - m_b)$.
    + So $b cm x = a$ exactly when $m - m_b = m_a$, that is, $m = m_a + m_b$. The unique solution is $(sg_a, m_a + m_b)$.
  ]
  #case[Case 2: $sg_a = sg_b$ and $m_a > m_b$][
    + $x = 0$ gives $b eq.not a$.
    + If $x$ lies on another ray, then $b cm x$ is $0$, or lies on the ray of $x$, or equals $(sg_b, m_b - m_x)$, whose magnitude is less than $m_b < m_a$. None of these is $a$.
    + If $x$ lies on the common ray, then $b cm x = (sg_a, m_b + m_x)$, which equals $a$ exactly when $m_x = m_a - m_b$.
    + The unique solution is $(sg_a, m_a - m_b)$.
  ]
  #case[Case 3: $a = b$][
    + $x = 0$ is a solution.
    + A nonzero $x$ on the ray of $b$ increases the magnitude, and a nonzero $x$ on another ray gives $0$, a number on the ray of $x$, or a number of magnitude less than $m_b$ (@def-cm). In no case is the result $b$.
    + The unique solution is $0$.
  ]
  #case[Case 4: $sg_a = sg_b$ and $m_a < m_b$][
    + $x = 0$ gives $b eq.not a$, and a nonzero $x$ on the ray of $b$ gives magnitude $m_b + m_x > m_a$.
    + Let $x$ lie on one of the other two rays. If $m_x >= m_b$, then $b cm x$ is $0$ or lies on the ray of $x$, so it is not $a$.
    + If $m_x < m_b$, then $b cm x = (sg_b, m_b - m_x)$, which equals $a$ exactly when $m_x = m_b - m_a$.
    + Either of the two other rays may carry $x$. The two solutions are the numbers of magnitude $m_b - m_a$ on those rays, that is, the two opposites of $(sg_b, m_b - m_a)$.
  ]
]

For example, $+2 se +9 = {-7, |7}$ and $|1 se |2 = {+1, -1}$. Although separation can have two values, they always have the same magnitude.

#proposition(name: [Separation measures distance @ellie])[Every element of $a se b$ has magnitude $d(a, b)$.] <prop-se-dist>
#leanfor("size_of_mem_se", "tdist_cm_left")

#proof[
  + Combining with $x$ moves a number by exactly $m_x$: $d(b, b cm x) = m_x$ for all $b$ and $x$. On one ray the magnitude changes by $m_x$. On two rays with $m_b >= m_x$ the result stays on the ray of $b$, $m_x$ closer to $0$. On two rays with $m_b < m_x$ the path runs from $b$ to $0$ and on to the result, a total length of $m_b + (m_x - m_b) = m_x$.
  + If $x in a se b$, then $b cm x = a$ (@def-se), so $m_x = d(b, b cm x) = d(b, a)$.
]

#figure(
  pair(
    labelled[$|1 se |2 = {+1, -1}$][#doodle(unit: 24, reach: 2, pts: (
      (armxy(2, 2), $b$, COL.at(2)), (armxy(2, 1), $a$, COL.at(2)),
      (armxy(0, 1), $+1$, COL.at(0)), (armxy(1, 1), $-1$, COL.at(1)),
    ))],
    labelled[$a se |2$ has two values][#doodle(unit: 24, reach: 2, pts: (
      (armxy(2, 2), $b = |2$, COL.at(2)), ((0, 0), $a = 0$, black),
    ), segs: (((0, 0), armxy(2, 2), 6pt + rgb("#D9822B").lighten(30%)),))],
  ),
  caption: [Left: two numbers pull $|2$ back to $|1$, and both have magnitude $1 = d(|1, |2)$. Right: for $b = |2$, every $a$ on the shaded segment, from $0$ up to but not including $|2$, gives two values of $a se b$.],
)

== Working with separation <se-rules>

Separation is well defined: by @thm-se the set $a se b$ is never empty and has at most two elements. What is not defined, when the set has two elements, is a single number "$a$ minus $b$", and the first remark at the end of this section explains why no rule can pick one of the two consistently. The following rules say exactly how far separation behaves like subtraction. For a set $S$ of numbers and $c in T$, write $c fu S = {c fu x : x in S}$.

#proposition(name: [Rules for separation])[
  For all $a, b in T$:
  + $x in a se b$ if and only if $b cm x = a$. Solving $b cm x = a$ for $x$ means computing $a se b$.
  + Combination undoes separation: $b cm x = a$ for every $x in a se b$.
  + Separation undoes combination up to a choice: $a in (a cm b) se b$, but this set can have a second element.
  + If $a se b$ has two elements, they are the two opposites of a single number on the ray of $b$. They have the same magnitude $d(a, b)$, lie on the two rays other than the ray of $b$, and are exchanged by the reflection of the tripod that fixes the ray of $b$.
  + Fusion distributes over separation: $c fu (a se b) = (c fu a) se (c fu b)$ for every $c eq.not 0$.
] <prop-se-rules>
#leanfor("mem_se", "fu_se")

#proof[
  + Statement 1 is @def-se.
  + Statement 2 is the implication from left to right in statement 1.
  + Since combination is commutative (@prop-basic), $b cm a = a cm b$. By statement 1 this says $a in (a cm b) se b$. For a second element, take $a = +1$ and $b = -1$: then $a cm b = 0$, and $0 se -1 = {+1, |1}$ by @thm-se.
  + By @thm-se the two-element cases are $a = 0 eq.not b$, with the opposites of $b$, and $sg_a = sg_b$, $m_a < m_b$, with the opposites of $(sg_b, m_b - m_a)$. In both cases the number lies on the ray of $b$, so its two opposites lie on the other two rays and share its magnitude, which is $d(a, b)$ by @prop-se-dist. The reflection fixing the ray of $b$ exchanges the other two rays and keeps magnitudes.
  + Let $c eq.not 0$. If $b cm x = a$, then $(c fu b) cm (c fu x) = c fu a$ by distributivity (@thm-distrib), so $c fu x in (c fu a) se (c fu b)$. Conversely, if $(c fu b) cm y = c fu a$, fuse both sides with $c^(-1)$ and use distributivity again: $b cm (c^(-1) fu y) = a$, so $y = c fu (c^(-1) fu y)$ lies in $c fu (a se b)$.
]

Three examples show how separation is used in practice.

- _An equation with one solution._ To solve $+2 cm x = -3$, compute $-3 se +2$. The signs differ, so Case 1 of @thm-se applies, and the only solution is $x = -5$.
- _An equation with two solutions._ To solve $|9 cm x = |2$, compute $|2 se |9$. The signs agree and $2 < 9$, so Case 4 applies: $x = -7$ or $x = +7$. Both work, and both have magnitude $d(|2, |9) = 7$.
- _An equation with no solution._ Choco rewrote the equation $x^3 cm +1 = 0$ as $x^3 in 0 se +1 = {-1, |1}$. Every nonzero cube lies on the ray of $+$ (@powers), so neither value can be a cube, and the equation has no solution on the tripod. This is the triaxial counterpart of $x^2 + 1 = 0$ over the reals, and it is the equation that the cube roots $eta$ and $mu$ of @eta are introduced to solve.

When an expression contains a separation, later operations apply to each element of the set. For instance $+3 fu (0 se +1) = {-3, |3}$, by statement 5 of @prop-se-rules or by direct computation.

== Separation from a flat sum <flat-se>

Separation inverts a combination of two numbers. The same question can be asked of a flat sum: given numbers $b_1, dots, b_n$ and a target $a$, find all $x$ with $flatsum(b_1, dots, b_n, x) = a$. Olivia Maxwell's _ray-pool method_ @olivia answers it by keeping the three ray totals of the $b_i$ and trying $x$ on each ray. The following theorem carries the method out in general. Write $t_sg$ for the ray total of the $b_i$ on the ray of $sg$. The number $x = 0$ is a solution exactly when $flatsum(b_1, dots, b_n) = a$; the theorem describes the nonzero solutions.

#theorem(name: [Flat separation])[
  Let $a = (sg, alpha) eq.not 0$, and let $tau$, $tau'$ be the two other signs. The nonzero solutions $x$ of $flatsum(b_1, dots, b_n, x) = a$ are:
  + on the ray of $sg$: the number $(sg, alpha + max(t_tau, t_tau') - t_sg)$, if its magnitude is positive;
  + on the ray of $tau$: if $t_sg - alpha > t_tau'$, the number $(tau, t_sg - alpha - t_tau)$, if its magnitude is positive; if $t_sg - alpha = t_tau' > t_tau$, every $(tau, m)$ with $0 < m <= t_tau' - t_tau$; otherwise none;
  + on the ray of $tau'$: the same with $tau$ and $tau'$ exchanged.
  For $a = 0$, let $u$ be the largest total. If it is attained on one ray only, the nonzero solutions are the numbers $(s, u - t_s)$ for the two other signs $s$. If it is attained on exactly two rays, they are the numbers $(s, m)$ with $0 < m <= u - t_s$, for the third sign $s$. If all three totals are equal, there are none.
] <thm-flat-se>

#proof[
  + Adding $x = (s, m)$ to the terms adds $m$ to the total on the ray of $s$ and changes nothing else. So $x$ is a solution exactly when the totals $t + m e_s$ have flat sum $a$ (@def-flat).
  + For $a = (sg, alpha)$ this means: the ray of $sg$ carries the largest total, and it exceeds the second largest by exactly $alpha$.
  + _$x$ on the ray of $sg$._ The totals are $t_sg + m$, $t_tau$, $t_tau'$. The condition reads $t_sg + m - max(t_tau, t_tau') = alpha$, which has the single solution $m = alpha + max(t_tau, t_tau') - t_sg$, valid if it is positive.
  + _$x$ on the ray of $tau$._ The totals are $t_sg$, $t_tau + m$, $t_tau'$. The condition reads $t_sg - max(t_tau + m, t_tau') = alpha$, that is, $max(t_tau + m, t_tau') = t_sg - alpha$.
  + If $t_sg - alpha > t_tau'$, the maximum must be $t_tau + m$, so $m = t_sg - alpha - t_tau$, valid if positive.
  + If $t_sg - alpha = t_tau'$, the condition holds exactly when $t_tau + m <= t_tau'$, that is, for $0 < m <= t_tau' - t_tau$; this range is nonempty exactly when $t_tau' > t_tau$.
  + If $t_sg - alpha < t_tau'$, the maximum is at least $t_tau' > t_sg - alpha$, and there is no solution.
  + _$a = 0$._ The condition is that the largest of the new totals is attained at least twice.
  + If $u$ is attained on one ray only, adding to that ray keeps it alone at the top. Adding $m$ to another ray $s$ gives a tie at the top exactly when $t_s + m = u$.
  + If $u$ is attained on exactly two rays, adding to one of them breaks the tie. Adding $m$ to the third ray $s$ keeps the tie exactly when $t_s + m <= u$.
  + If all three totals are equal, adding $m > 0$ to any ray leaves that ray alone at the top.
]

For a single term $b$, the totals are $m_b$ on the ray of $b$ and $0$ elsewhere, and the theorem reduces to the separation table (@thm-se): for instance, when $sg_a = sg_b$ and $m_a < m_b$, step 5 applies on each of the two other rays and gives the two opposites of $(sg_b, m_b - m_a)$. With more terms, intervals of solutions appear exactly in the boundary case $t_sg - alpha = t_tau'$ of step 6. The example of the next remark, $flatsum(+10, -5, |r) = +5$ for every $0 <= r <= 5$, is such a case. The theorem was checked against a direct scan on $3000$ random examples (`notes/flat/flat_separation.py`).

#remark(name: [two common errors])[
  + Separation is not combination with a negative. Since $+2$ has the two opposites $-2$ and $|2$, combining $-3$ with an opposite of $+2$ gives $-5$ or $-1$, but only $-5$ solves $+2 cm x = -3$. The Onze-Hong method shows that the two procedures agree except when $a$ and $b$ are nonzero and on different rays @ellie. Nor can one opposite be chosen consistently as _the_ negative. On the real line, taking the negative twice returns the original number. A rule that picks one opposite of each number and has this property would split the three numbers of magnitude $1$ into pairs, and three objects cannot be split into pairs.
  + Simplifying a flat sum term by term loses solutions. In the equation $flatsum(+10, -2, x) = +5$, replacing $+10$ and $-2$ by $+8$ suggests $x = |3$, but $flatsum(+10, -2, |3) = +7$. The correct method, which Olivia Maxwell calls the _ray-pool method_ @olivia, keeps the three ray totals $(10, 2, 0)$ and tests $x$ on each ray, as in @thm-flat-se; the solutions are $x = -3$ and $x = |5$. Flat equations can even have intervals of solutions: $flatsum(+10, -5, |r) = +5$ for every $0 <= r <= 5$.
]

#remark(name: [assimilation])[Since brackets matter, one may ask for an operation that moves them: an _assimilation_ $smash$ with $a cm (b cm c) = (a cm b) smash c$ for all $a, b, c$ (k @kassim; the name is due to Vandell). None exists, because $a cm b$ forgets too much: $+1 cm (-1 cm |1.5) = +0.5$ and $+2 cm (-2 cm |1.5) = +1.5$, although $+1 cm -1 = +2 cm -2 = 0$, so $0 smash |1.5$ would have to take both values. #lean("no_assimilation") k observed that separation does the job in one regime: if $a$, $b$, $c$ lie on three different rays with $m_a > m_b >= m_c$, then $(a cm b) se c$ has a single element, and it is $a cm (b cm c)$. #lean("k_case_one")]

// =====================================================================================================
= Fusion <fusion>

== Definition

On the real line, the sign of a product is the product of the signs, and the magnitude is the product of the magnitudes. With the signs identified with $ZZ_3$, the analogue is to add signs and multiply magnitudes.

#definition(name: [Fusion @otoor])[
  For $a, b in T$,
  $
  a fu b = cases(
    0 & "if" a = 0 "or" b = 0,
    (sg_a + sg_b, m_a m_b) & "if" a eq.not 0 "and" b eq.not 0.
  )
  $
] <def-fu>
#leanfor("fu", "fu_zero", "zero_fu")

The definition is well posed: if $a$ and $b$ are nonzero, then $sg_a + sg_b in ZZ_3$ and $m_a m_b > 0$, so $a fu b$ is a nonzero element of $T$. All the properties below are checked against the following criterion for equality, which holds because a nonzero number determines its sign and magnitude.

#lemma(name: [Equality])[For $x, y in T$, $x = y$ if and only if either $x = y = 0$, or both are nonzero with $sg_x = sg_y$ and $m_x = m_y$.] <lem-eq>

#proposition(name: [The identity of fusion])[The number $+1 = (0, 1)$ satisfies $a fu +1 = +1 fu a = a$ for every $a in T$, and it is the only element of $T$ with this property. In fact it is the only $e in T$ with $a fu e = a$ for every $a$.] <prop-fu-id>
#leanfor("pOne_isIdentity", "fu_identity_unique")

#proof[
  We follow the Onze-Hong method, which proves existence and uniqueness separately.

  #case[$+1$ is an identity][
    + If $a = 0$, then $a fu +1 = +1 fu a = 0 = a$, by the first case of @def-fu.
    + If $a eq.not 0$, then $a fu +1 = (sg_a + 0, m_a dot 1) = (sg_a, m_a) = a$.
    + Likewise $+1 fu a = (0 + sg_a, 1 dot m_a) = a$.
  ]
  #case[No other element is an identity][
    + Suppose that $e in T$ satisfies $a fu e = a$ for every $a$.
    + Then $e eq.not 0$, since $+1 fu 0 = 0 eq.not +1$.
    + Take $a = +1$. The equation $+1 fu e = +1$ reads $(0 + sg_e, 1 dot m_e) = (0, 1)$.
    + By @lem-eq, $sg_e = 0$ and $m_e = 1$. Hence $e = (0, 1) = +1$.
  ]
]

#proposition(name: [Fusion is a commutative monoid])[For all $a, b, c in T$, $a fu b = b fu a$ and $(a fu b) fu c = a fu (b fu c)$. Moreover $0 fu a = 0$ for every $a$, and $a fu b = 0$ only if $a = 0$ or $b = 0$.] <prop-fu-monoid>
#leanfor("fu_comm", "fu_assoc")

#proof[
  #case[Commutativity][
    + If $a$ or $b$ is $0$, both sides are $0$.
    + Otherwise both sides are nonzero. Their signs $sg_a + sg_b$ and $sg_b + sg_a$ agree, because addition in $ZZ_3$ is commutative, and their magnitudes $m_a m_b$ and $m_b m_a$ agree. By @lem-eq the two sides are equal.
  ]
  #case[Associativity][
    + If any of $a$, $b$, $c$ is $0$, both sides are $0$, since $0$ is absorbing.
    + Otherwise both sides are nonzero, with signs $(sg_a + sg_b) + sg_c = sg_a + (sg_b + sg_c)$ and magnitudes $(m_a m_b) m_c = m_a (m_b m_c)$, by associativity in $ZZ_3$ and in $RR$. By @lem-eq the two sides are equal.
  ]
  #case[The zero][
    + $0 fu a = 0$ is the first case of @def-fu.
    + If $a$ and $b$ are nonzero, then $m_a m_b > 0$, so $a fu b eq.not 0$.
  ]
]

#proposition(name: [Inverses])[Every nonzero $a = (sg, m)$ has exactly one inverse for fusion, namely $a^(-1) = (-sg, 1 slash m)$: that is, $a fu a^(-1) = a^(-1) fu a = +1$, and no other $x$ satisfies $a fu x = +1$. The number $0$ has no inverse.] <prop-fu-group>
#leanfor("inv", "fu_inv", "inv_unique")

#proof[
  #case[Existence][
    + $a fu a^(-1) = (sg - sg, m dot 1 slash m) = (0, 1) = +1$.
    + $a^(-1) fu a = +1$ by commutativity (@prop-fu-monoid).
  ]
  #case[Uniqueness][
    + Suppose that $a fu x = +1$. Then $x eq.not 0$, since $a fu 0 = 0$.
    + By @def-fu and @lem-eq, $sg + sg_x = 0$ and $m m_x = 1$.
    + So $sg_x = -sg$ and $m_x = 1 slash m$, that is, $x = a^(-1)$.
  ]
  #case[The zero][
    + $0 fu x = 0 eq.not +1$ for every $x$, so $0$ has no inverse.
  ]
]

Together, these say that the nonzero numbers form an abelian group under fusion, and that $0$ is an absorbing element (@structure). Division is now defined as separation was: by solving an equation.

#definition(name: [Diffusion @otoor])[For $a, b in T$ with $b eq.not 0$, the _diffusion_ $a fi b$ is the unique $x in T$ with $b fu x = a$.] <def-fi>

#theorem(name: [Diffusion table])[
  For $b eq.not 0$ the equation $b fu x = a$ has exactly one solution, so diffusion is well defined, and
  $
  a fi b = cases(
    0 & "if" a = 0,
    (sg_a - sg_b, m_a slash m_b) & "if" a eq.not 0,
  )
  $
  that is, $a fi b = a fu b^(-1)$. If $b = 0$, the equation has no solution when $a eq.not 0$ and every $x$ as a solution when $a = 0$, so diffusion by $0$ is undefined.
] <thm-fi>
#leanfor("fi", "fi_fu", "fi_eq_fu_inv")

#proof[
  Let $b eq.not 0$.

  #case[Existence][
    + Put $x = a fu b^(-1)$.
    + Then $b fu x = b fu (a fu b^(-1)) = a fu (b fu b^(-1)) = a fu +1 = a$, by @prop-fu-monoid, @prop-fu-group and @prop-fu-id.
    + Writing $x$ out with @def-fu gives the two cases of the table.
  ]
  #case[Uniqueness][
    + Suppose that $b fu x = b fu y$.
    + Fusing both sides with $b^(-1)$ and using associativity gives $(b^(-1) fu b) fu x = (b^(-1) fu b) fu y$, that is, $+1 fu x = +1 fu y$.
    + Hence $x = y$.
  ]
  #case[Division by zero][
    + $0 fu x = 0$ for every $x$.
    + So $0 fu x = a$ has no solution if $a eq.not 0$, and every $x$ is a solution if $a = 0$.
  ]
]

Thus $-1 fu -1 = (1 + 1, 1) = |1$, not $+1$. #lean("mOne_sq") The rule that signs add in $ZZ_3$ forces this, and we shall see that no reasonable alternative exists. The sign tables of fusion and diffusion are shown below; in this table and in every later sign table, the column gives the sign of $a$ and the row the sign of $b$.

#pair(otable($fu$, (a, b) => a + b, cs: 26pt), otable($fi$, (a, b) => a - b, cs: 26pt))

Fusion by a number of magnitude $1$ changes only the sign. We write $sg x$ for $(sg, 1) fu x$; for instance $-x = -1 fu x$. This extends the notation $+3$, $-3$, $|3$, but note that $-(-3) = |3$: the number $-x$ is $x$ turned through a third of a turn, not an opposite of $x$.

#remark[Since combination gives every number two opposites, the server asked whether fusion could also give a number a second inverse, a _pleconator_ $p$ with $p fu a = +1$ and $p fu (+1 fi a) = +1$. It cannot: inverses in a group are unique, so $p = +1 fi a$, then $(+1 fi a)^2 = +1$ and $a = +1$. #lean("pleconator")]

== Distributivity

#theorem(name: [Distributivity @otoor])[
  For all $a, b, c in T$,
  $
  a fu (b cm c) = (a fu b) cm (a fu c) quad "and" quad (a cm b) fu c = (a fu c) cm (b fu c).
  $
  Fusion by a nonzero number also distributes over separation, as an equality of sets, and diffusion distributes on the right: $(a cm b) fi c = (a fi c) cm (b fi c)$ for $c eq.not 0$.
] <thm-distrib>
#leanfor("fu_cm", "cm_fu", "fu_se", "fi_cm", "inv_fu_fu")

The idea of the proof is geometric. Fusion by a nonzero $a$ turns the whole tripod through $sg_a$ and stretches it by the factor $m_a$. This preserves whether two numbers lie on the same ray, and which of two magnitudes is larger, and these are the only things on which combination depends (@fig-turn).

#figure(
  pair(
    labelled[before: $b = +3$, $c = |1$][#doodle(unit: 13, reach: 6, pts: (
      (armxy(0, 3), $b$, COL.at(0), (-4, -18)), (armxy(2, 1), $c$, COL.at(2)), (armxy(0, 2), $b cm c$, black, (4, 2)),
    ))],
    text(size: 1.3em)[$limits(arrow.long)^(fu -2)$],
    labelled[after fusion by $-2$][#doodle(unit: 13, reach: 6, pts: (
      (armxy(1, 6), $-6$, COL.at(1), (-6, -20)), (armxy(0, 2), $+2$, COL.at(0)), (armxy(1, 4), $-4$, black, (2, 3)),
    ))],
  ),
  caption: [Fusion by $-2$ turns the tripod through a third of a turn and doubles every magnitude, so the comparison that decides a combination is unchanged: $-6 cm +2 = -4 = -2 fu (+3 cm |1)$.],
) <fig-turn>

#proof[
  + By commutativity of both operations, the second identity follows from the first.
  + If $a = 0$, both sides of the first identity are $0$. If $b = 0$, both sides are $a fu c$, and if $c = 0$, both are $a fu b$. So let $a$, $b$, $c$ be nonzero.

  #case[Case 1: $sg_b = sg_c$][
    + $b cm c = (sg_b, m_b + m_c)$, so $a fu (b cm c) = (sg_a + sg_b, m_a (m_b + m_c))$.
    + $a fu b = (sg_a + sg_b, m_a m_b)$ and $a fu c = (sg_a + sg_c, m_a m_c)$ have the same sign.
    + So $(a fu b) cm (a fu c) = (sg_a + sg_b, m_a m_b + m_a m_c)$, the same number.
  ]
  #case[Case 2: $sg_b eq.not sg_c$ and $m_b > m_c$][
    + $b cm c = (sg_b, m_b - m_c)$, so $a fu (b cm c) = (sg_a + sg_b, m_a (m_b - m_c))$.
    + The signs $sg_a + sg_b$ and $sg_a + sg_c$ are different, and $m_a m_b > m_a m_c$.
    + So $(a fu b) cm (a fu c) = (sg_a + sg_b, m_a m_b - m_a m_c)$, the same number.
  ]
  #case[Case 3: $sg_b eq.not sg_c$ and $m_b < m_c$][
    + This is Case 2 with $b$ and $c$ exchanged. Both sides equal $(sg_a + sg_c, m_a (m_c - m_b))$.
  ]
  #case[Case 4: $sg_b eq.not sg_c$ and $m_b = m_c$][
    + $b cm c = 0$, so $a fu (b cm c) = 0$.
    + $a fu b$ and $a fu c$ have different signs and equal magnitudes, so their combination is $0$ as well.
  ]
  #case[Separation and diffusion][
    + Let $a eq.not 0$ and $x in b se c$, so that $c cm x = b$.
    + By the first identity, $(a fu c) cm (a fu x) = a fu b$, so $a fu x in (a fu b) se (a fu c)$.
    + The same argument with $a^(-1)$ in place of $a$ gives the reverse inclusion.
    + The statement for diffusion follows, because $x fi c = x fu c^(-1)$.
  ]
]

Diffusion does not distribute on the left: $+1 fi (+1 cm +1) = +1 slash 2$, whereas $(+1 fi +1) cm (+1 fi +1) = +2$. #lean("fi_not_left_distrib")

== Uniqueness and symmetry

Was fusion the only possible choice? It has been argued with the Onze-Hong method @ellie that every map $T -> T$ preserving combination is either the zero map or of the form $(sg, m) |-> (pi(sg), c m)$ for a constant $c > 0$ and a permutation $pi$ of the signs. Granting this, fusion by a fixed nonzero number permutes the signs, by distributivity; if the multiplication is associative, these permutations form a group acting simply transitively on three signs, which must be the cyclic group of order $3$, that is, addition in $ZZ_3$. So every associative multiplication that distributes over combination and is not identically zero would be fusion, up to the choice of the identity sign and a rescaling. We have not checked a complete proof of the first claim, which is not formalised, and we do not use it below.

The symmetries of the structure, by contrast, can be determined completely. An _automorphism_ of $(T, cm, fu)$ is a bijection $f : T -> T$ with $f(x cm y) = f(x) cm f(y)$ and $f(x fu y) = f(x) fu f(y)$ for all $x, y in T$.

#proposition(name: [The mirror is the only symmetry])[The automorphisms of $(T, cm, fu)$ are the identity and the mirror. In particular $overline(x cm y) = overline(x) cm overline(y)$ and $overline(x fu y) = overline(x) fu overline(y)$ for all $x, y in T$.] <prop-aut>
#leanfor("mirror_cm", "mirror_fu")

#proof[
  #case[The mirror is an automorphism][
    + The mirror is a bijection, since it is its own inverse.
    + It negates signs in $ZZ_3$, and negation respects the addition of signs, so it respects fusion.
    + It preserves magnitudes and whether two numbers lie on the same ray, which is all that combination depends on (@def-cm), so it respects combination.
  ]
  #case[There are no others][
    + Let $f$ be an automorphism. Since $f$ is a bijection that preserves fusion, it maps the identity $+1$ to itself and the absorbing element $0$ to itself.
    + The cubes are exactly the numbers on the ray of $+$, together with $0$: for $(sg, m) eq.not 0$ we have $(sg, m)^3 = (3 sg, m^3) = (0, m^3)$, and every $(0, m)$ is the cube of $(0, m^(1 slash 3))$.
    + Since $f$ preserves fusion and is a bijection, it maps the cubes onto the cubes, so it maps the ray of $+$ onto itself.
    + On the ray of $+$, combination adds magnitudes and fusion multiplies them. So $f$ induces a bijection $g$ of the positive reals with $g(r + s) = g(r) + g(s)$ and $g(r s) = g(r) g(s)$.
    + Since $g(r + s) = g(r) + g(s) > g(r)$, the map $g$ is increasing. An increasing additive map is $g(r) = c r$ for a constant $c > 0$, and multiplicativity gives $c^2 = c$, so $c = 1$. Hence $f$ fixes the ray of $+$ pointwise.
    + $f(-1)^3 = f((-1)^3) = f(+1) = +1$, so $f(-1)$ is one of the cube roots $+1$, $-1$, $|1$ of $+1$ (@prop-roots). It is not $+1$, since $f$ is injective.
    + Every nonzero number is $(sg, 1) fu (+m)$, and $(sg, 1)$ is a power of $-1$. So $f$ is determined by $f(-1)$: it is the identity if $f(-1) = -1$, and the mirror if $f(-1) = |1$.
  ]
]

The Lean file proves that the mirror is an automorphism. That there are no others is proved, for any number of rays, in the companion file `lean/Hedgehog.lean` (`isAut_iff`, `card_three`; see @sec-galois).

== The algebraic structure <structure>

We can now say precisely what kind of algebraic object $T$ is. Recall the standard terms for a set with one binary operation, called a _magma_. A magma is a _semigroup_ if the operation is associative, and a _monoid_ if in addition it has an identity. It is a _quasigroup_ if each equation $b dot x = a$ and $x dot b = a$ has exactly one solution, and a _loop_ if it is a quasigroup with an identity. A _group_ is an associative loop, or equivalently a monoid in which every element has an inverse.

#proposition(name: [The structure of $(T, cm)$])[
  $(T, cm)$ is a commutative magma with identity $0$ in which every equation $b cm x = a$ has one or two solutions. It is neither associative nor cancellative, and it is not a quasigroup. In particular it is neither a monoid nor a loop, and so not a group.
] <prop-cm-structure>
#leanfor("cm_comm", "zero_isIdentity", "se_nonempty", "se_ncard_le_two", "cm_not_assoc")

#proof[
  + Commutativity and the identity are @prop-basic.
  + Associativity fails by @prop-inv-unique.
  + The solutions of $b cm x = a$ form the set $a se b$, which has one or two elements by @thm-se.
  + Cancellation fails: $|2 cm +1 = |1 = |2 cm -1$, although $+1 eq.not -1$.
  + The same equation shows that $|2 cm x = |1$ has two solutions. A quasigroup requires exactly one, so $(T, cm)$ is not a quasigroup.
  + A loop is a quasigroup with identity, and a monoid is associative, so $(T, cm)$ is neither; a group is both.
]

Weak forms of associativity do hold. Every bracketing of terms lying on at most two rays gives the same result (@lem-two-rays). Hence $(T, cm)$ is _power-associative_, meaning that all bracketings of $x cm x cm dots.c cm x$ agree, and _flexible_, meaning that $x cm (y cm x) = (x cm y) cm x$. Associativity fails only when three rays are involved, and @thm-middle says exactly when.

#proposition(name: [The structure of $(T, fu)$])[
  $(T, fu)$ is a commutative monoid with identity $+1$, in which $0$ is absorbing. The nonzero numbers form an abelian group, and
  $
  (T^times, fu) tilde.equiv ZZ_3 times RR_(>0) tilde.equiv ZZ_3 times RR,
  $
  where the second isomorphism is $(sg, m) |-> (sg, ln m)$. Thus $(T, fu)$ is a group with a zero adjoined.
] <prop-fu-structure>
#leanfor("fu_comm", "fu_assoc", "pOne_isIdentity", "fu_inv", "lg_fu", "lg_inj", "lg_surj")

#proof[
  + $(T, fu)$ is a commutative monoid with identity $+1$ in which $0$ is absorbing, by @prop-fu-monoid and @prop-fu-id.
  + Every nonzero number has an inverse, by @prop-fu-group, and the product of nonzero numbers is nonzero, so $T^times$ is an abelian group.
  + On nonzero numbers, fusion adds signs in $ZZ_3$ and multiplies magnitudes in $RR_(>0)$. This is the group operation of $ZZ_3 times RR_(>0)$, which gives the first isomorphism.
  + The natural logarithm is an isomorphism from $(RR_(>0), dot)$ to $(RR, +)$, which gives the second.
]

Neither operation, then, makes the whole of $T$ a group. Taken together, $(T, cm, fu)$ satisfies every axiom of a field except two: combination is not associative, and additive inverses are not unique. The table summarises the comparison with the real numbers.

#align(center, text(size: 0.92em, table(columns: 4, align: (left, center, center, center), stroke: 0.5pt + luma(180), inset: (x: 6pt, y: 4pt),
  [], [*$(RR, +)$*], [*$(T, cm)$*], [*$(T, fu)$*],
  [commutative], [yes], [yes], [yes],
  [identity], [$0$], [$0$], [$+1$],
  [associative], [yes], [no; yes on two rays], [yes],
  [inverses], [one each], [two each, for $x eq.not 0$], [one each, for $x eq.not 0$],
  [solutions of $b dot x = a$], [exactly one], [one or two], [exactly one, for $b eq.not 0$],
  [cancellative], [yes], [no], [yes, for nonzero elements],
  [type], [abelian group], [commutative unital magma], [abelian group with zero],
)))

== Numbers as vectors <vectors>

Leon observed that the sign of a triaxial number plays the part of a direction and its magnitude the part of a length, so that triaxial numbers can be read as vectors. The reading is exact once the right space is chosen. Let $e_+$, $e_-$, $e_|$ be an orthonormal basis of $RR^3$, one axis for each sign, and send the number $x = (sg, m)$ to the vector $iota(x) = m e_sg$, and $0$ to $0$. The triaxial numbers become the vectors on the three positive half-axes, that is, the vectors with nonnegative coordinates of which at most one is nonzero. The ray totals of @def-flat are the coordinates of a sum of such vectors.

#proposition(name: [Triaxial numbers as vectors])[
  Let $F : RR^3 -> T$ send a vector $t$ to $(sg, t_1 - t_2)$, where $t_1 >= t_2 >= t_3$ are its coordinates in decreasing order and $t_1$ is the coordinate along $e_sg$, or to $0$ if $t_1 = t_2$. Then for all $x, y, x_1, dots, x_n in T$:
  + $d(x, y) = norm(iota(x) - iota(y))_1$, the sum of the absolute values of the coordinates;
  + $flatsum(x_1, dots, x_n) = F(iota(x_1) + dots.c + iota(x_n))$, and in particular $x cm y = F(iota(x) + iota(y))$;
  + $iota(x fu (tau, c)) = c P^tau iota(x)$, where $P$ is the cyclic permutation $e_+ -> e_- -> e_| -> e_+$ of the axes;
  + $F(t + s (e_+ + e_- + e_|)) = F(t)$ for every vector $t$ and every real $s$.
] <prop-vectors>

#proof[
  + _Distance._ For $x$ and $y$ on the same ray, $iota(x) - iota(y)$ has one nonzero coordinate, $m_x - m_y$, and norm $abs(m_x - m_y)$. On different rays it has two, $m_x$ and $-m_y$, and norm $m_x + m_y$. Both agree with @def-metric.
  + _Flat sum._ The coordinates of $iota(x_1) + dots.c + iota(x_n)$ are the ray totals, and applying $F$ to them is @def-flat. For two terms the flat sum is $x cm y$, by @prop-flat.
  + _Fusion._ Fusion with $(tau, c)$ adds $tau$ to the sign and multiplies the magnitude by $c$. So $m e_sg$ becomes $c m e_(sg + tau) = c P^tau (m e_sg)$.
  + _The diagonal._ Adding $s$ to every coordinate changes neither their order nor their differences, so $F$ does not change.
]

This description also explains why the rest of the paper does not use vector notation. The triaxial numbers do not form a vector space: the vector sum of two numbers on different rays lies on neither half-axis, so combination cannot be the vector sum. Each operation is a vector operation, followed in the case of combination by one nonlinear step. Fusion with a fixed number is linear: it permutes the axes cyclically and scales. Combination adds the two vectors and applies $F$, which returns the sum, generally lying off the axes, to one of them. The flat sum adds all its terms first and applies $F$ once; a bracketing applies $F$ after every step, and since $F$ is not additive, the results differ (@thm-gap). Because $F$ commutes with the permutations of the axes and with multiplication by positive numbers, fusion distributes over combination (@thm-distrib). The three-dimensional pictures of combination by Claud @claud are drawn in this space.

The same construction with two signs uses $RR^2$, with axes $e_+$ and $e_-$. By property (4), $F$ depends only on $t_+ - t_-$, and as $t$ runs over the plane, $t_+ - t_-$ runs over the whole real line, which the two half-axes fill. So with two signs $F$ is the linear map $t |-> t_+ - t_-$, nothing is lost, and the real sum is associative. With three signs, property (4) says that $F$ depends only on the image of $t$ in the plane $RR^3 slash RR(1, 1, 1)$, and the three half-axes fill only a tripod inside that plane. The extra dimension is what combination folds away.

That plane is the plane of the planar companion. Sending $t$ to $t_+ + t_- omega + t_| omega^2$ identifies $RR^3 slash RR(1, 1, 1)$ with $CC$, because $1 + omega + omega^2 = 0$, and turns the three half-axes into the three rays at angles of $120 degree$. In the plane, $F$ becomes the _fold_ of @fig-fold. Each ray owns the sector of $120 degree$ around it, bounded by the continuations of the other two rays through $0$. A point in the sector of $sg$ folds to the point of that ray whose magnitude is $x - abs(y) slash sqrt(3)$, in coordinates in which the ray is the positive $x$-axis, and points on the boundaries fold to $0$. The planar companion keeps vector addition and drops the fold. The tripod keeps the rays and pays for them with the fold.

#figure(
  fold-figure(sums: ((((0, 5), (2, 7)), $|2$, (7, -6)), (((0, 3), (1, 2)), $+1$, (7, 0)))),
  caption: [Combination as vector addition followed by the fold. Each ray owns the shaded sector of $120 degree$ around it; the dashed lines are the rays continued through $0$. All points on one chevron fold to the point where the chevron meets the ray, and points on the dashed lines fold to $0$. Two examples: the vector sum of $+5$ and $|7$ (hollow dot, lower right) lies on the chevron of $|2$, so $+5 cm |7 = |2$; the vector sum of $+3$ and $-2$ (upper right) folds to $+1$.],
) <fig-fold>

// =====================================================================================================
= Powers, roots and logarithms <powers>

== Integer powers

Powers are defined by repeated fusion @otoor: $a^0 = +1$, $a^(n + 1) = a^n fu a$, and $a^(-n) = (a^(-1))^n$ for nonzero $a$.

#proposition[
  For nonzero $a = (sg, m)$ and $n in ZZ$, $a^n = (n sg, m^n)$: the sign is multiplied by $n$ in $ZZ_3$, and the magnitude is raised to the power $n$. The usual laws hold: $a^(p + q) = a^p fu a^q$, $a^(p q) = (a^p)^q$ and $(a fu b)^n = a^n fu b^n$.
] <prop-zpow>
#leanfor("zpow", "zpow_succ", "zpow_one", "zpow_zero", "zpow_add", "zpow_neg", "zpow_mul", "fu_zpow", "zpow_sign_add_three")

#proof[
  + For $n = 0$ and $n = 1$ the formula reads $a^0 = (0, 1) = +1$ and $a^1 = a$.
  + If $a^n = (n sg, m^n)$ for some $n >= 0$, then $a^(n + 1) = a^n fu a = (n sg + sg, m^n m) = ((n + 1) sg, m^(n + 1))$, by @def-fu. By induction the formula holds for all $n >= 0$.
  + For $n > 0$, $a^(-n) = (a^(-1))^n = (n (-sg), (1 slash m)^n) = (-n sg, m^(-n))$, using @prop-fu-group.
  + By the formula, each law is a statement about signs in $ZZ_3$ together with a statement about positive reals: $(p + q) sg = p sg + q sg$ and $m^(p + q) = m^p m^q$; $(p q) sg = q (p sg)$ and $m^(p q) = (m^p)^q$; $n (sg_a + sg_b) = n sg_a + n sg_b$ and $(m_a m_b)^n = m_a^n m_b^n$. All of these hold.
]

#example[The power $(-2)^5$ has sign $5 dot 1 = 2$, that is $|$, and magnitude $32$, so $(-2)^5 = |32$. Repeated fusion gives the same: $-2$, $|4$, $+8$, $-16$, $|32$.]

The powers of $+2$, $-2$ and $|2$ for $n = -2, dots, 8$ are as follows.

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

Two facts about $ZZ_3$ explain the pattern. Since $3 = 0$, every cube lies on the ray of $+$. #lean("cube_sign") Since $2 = -1$, squaring exchanges $-$ and $|$: the square of $a$ has the sign of the mirror $overline(a)$, which is also the sign of $a^(-1)$. #lean("zpow_two_sign") The first fact is the triaxial counterpart of the real fact that every square is positive, and it will lead to new numbers in @eta.

== Roots <roots>

An $n$-th root of $c$ is a solution of $x^n = c$. On the real line a positive number has two square roots and one cube root, and a negative number has no square root and one cube root. On the tripod the answer depends on a single question: whether the prime $3$ divides $n$.

#proposition(name: [Roots])[
  Let $n >= 1$ and $c = (tau, a) eq.not 0$. The $n$-th roots of $c$ are the numbers $(sg, a^(1 slash n))$ with $n sg = tau$ in $ZZ_3$. Hence:
  + if $3 divides.not n$, then $c$ has exactly one $n$-th root, and its sign is $n tau$, the sign of $c^n$;
  + if $3 divides n$ and $c$ lies on the ray of $+$, then $c$ has exactly three $n$-th roots, one on each ray;
  + if $3 divides n$ and $c$ lies on another ray, then $c$ has no $n$-th root.
  The only $n$-th root of $0$ is $0$.
] <prop-roots>

#proof[
  + A root of $c eq.not 0$ is nonzero, since $0^n = 0$. Write $x = (sg, m)$.
  + By @prop-zpow, $x^n = (n sg, m^n)$. By @lem-eq, $x^n = c$ exactly when $n sg = tau$ and $m^n = a$.
  + The equation $m^n = a$ has the single positive solution $m = a^(1 slash n)$.
  + If $3 divides.not n$, then $n equiv 1$ or $n equiv 2$ modulo $3$. In both cases $n^2 equiv 1$, so $n$ is its own inverse in $ZZ_3$, and $n sg = tau$ has exactly one solution, $sg = n tau$.
  + If $3 divides n$, then $n sg = 0$ for every $sg$. So $n sg = tau$ holds for all three signs when $tau = 0$, and for none when $tau eq.not 0$.
  + Finally, $x^n = 0$ forces $x = 0$, since the powers of a nonzero number are nonzero.
]

The cases $n = 2$ and $n = 3$ are formalised: the square root is unique, and $-1$ has no cube root. #lean("sqrt_unique", "no_cube_root") The table gives the $n$-th roots of $+a$, $-a$ and $|a$ for $a > 0$; each root has magnitude $a^(1 slash n)$, and only its sign is shown. It is the inverse of the table of powers above.

#{
  let ns = range(1, 10)
  set text(size: 0.85em)
  align(center, table(
    columns: (auto,) + (27pt,) * ns.len(), align: center + horizon, inset: (x: 2pt, y: 5pt),
    [$n$], ..ns.map(n => [$#n$]),
    ..range(3).map(t => ([roots of $#signs.at(t) a$],) + ns.map(n => {
      if calc.rem(n, 3) != 0 {
        let sg = mod3(n * t)
        table.cell(fill: tint.at(sg))[#signs.at(sg)]
      } else if t == 0 {
        table.cell(fill: luma(244))[#text(size: 0.9em)[$+ thin - thin |$]]
      } else {
        text(size: 0.8em, fill: luma(140))[none]
      }
    })).flatten(),
  ))
}

The entries "none" are the places where the tower of signs helps. On nine rays, with the names of @fig-nine, the same question has the following answers. Each entry names the units on whose rays the roots lie; each root has magnitude $a^(1 slash n)$.

#{
  let ns = range(1, 10)
  let inv9(n) = range(9).filter(k => calc.rem(n * k, 9) == 1).first()
  set text(size: 0.8em)
  align(center, table(
    columns: (auto,) + (33pt,) * ns.len(), align: center + horizon, inset: (x: 1.5pt, y: 4.5pt),
    [$n$], ..ns.map(n => [$#n$]),
    ..(0, 3, 6).map(t => ([roots of #if t == 0 [$+a$] else if t == 3 [$-a$] else [$|a$]],) + ns.map(n => {
      let sols = range(9).filter(k => calc.rem(n * k, 9) == t)
      if sols.len() == 0 { text(size: 0.85em, fill: luma(140))[none] }
      else if sols.len() == 9 { table.cell(fill: luma(244))[all nine] }
      else if sols.len() == 1 { table.cell(fill: ninecol(sols.at(0)).lighten(80%))[#ninename.at(sols.at(0))] }
      else { table.cell(fill: luma(244), text(size: 0.85em, sols.map(k => ninename.at(k)).join([, ]))) }
    })).flatten(),
  ))
}

So the cube roots of $-3$ are $root(3, 3) thin eta$, $root(3, 3) (-eta)$ and $root(3, 3) (|eta)$, and those of $|3$ are $root(3, 3) thin mu$, $root(3, 3) (-mu)$ and $root(3, 3) (|mu)$. The sixth roots of $-a$ lie on the rays of $mu$, not of $eta$, since $6 dot 2 = 12 equiv 3$ modulo $9$. The ninth roots of $-a$ and $|a$ are still missing; they need the $27$ signs of the next level. In general, write $n = 3^v w$ with $3 divides.not w$. The $n$-th roots of $-a$ and $|a$ first appear at level $v + 1$, the first level whose number of signs has more factors of $3$ than $n$, and in the whole tower there are $3^v$ of them (@prop-tower-roots).

For example, $+3$ has the three cube roots $+root(3, 3)$, $-root(3, 3)$ and $|root(3, 3)$, while $-3$ and $|3$ have none. On the other hand $+3$ has only one square root, $+sqrt(3)$, because $(-sqrt(3))^2 = |3$. The real line has the opposite pattern: two square roots and one cube root. Both patterns come from the same source. A power $x |-> x^n$ multiplies signs by $n$. If $n$ is prime to the number of signs, this permutes the signs, and roots exist and are unique. If $n$ shares a prime factor with the number of signs, signs are lost, and roots either fail to exist or come in groups. On the real line that prime is $2$; on the tripod it is $3$.

So among the exponents $n = 2, 3, 4, dots$, only the factors of $3$ cause any difficulty. Writing $n = 3^v w$ with $3 divides.not w$, the power $x |-> x^w$ only relabels the signs, while $x |-> x^(3^v)$ sends every number to the ray of $+$. The primes other than $3$ return in @sec-primes, where each of them names a symmetry; the prime $3$ is the one that the tower of signs (@eta) is built to repair.

== Logarithms

Otoor's draft @otoor defined $a^b = exp(b ln a)$, with $exp$ given by its power series. This cannot work as it stands. A logarithm that turns fusion into combination cannot detect the sign. #lean("log_forgets_sign") Indeed, if $ln(a fu b) = ln a cm ln b$ for all nonzero $a, b$, then $ln(+1) = 0$; and $ln(-1) = 0$ as well, since otherwise $ln(|1) = ln(-1) cm ln(-1)$ would double its magnitude and $ln(+1) = ln(|1) cm ln(-1)$ would triple it. In the other direction, there is no non-constant map turning combination into fusion at all (@thm-no-hom). #lean("no_exponential")

What does work is to keep the sign beside the logarithm of the magnitude. This is the isomorphism of @prop-fu-structure. Its values are pairs $(k, x)$ with $k in ZZ_3$ and $x in RR$, added componentwise: the same shape as a nonzero number $(sg, m)$, with the magnitude replaced by its logarithm.

#definition(name: [Logarithm])[For $a = (sg, m) eq.not 0$, let $log a = (sg, ln m) in ZZ_3 times RR$.] <def-lg>
#leanfor("lg")

#proposition[The map $log$ is a bijection from $T^times$ to $ZZ_3 times RR$, with $log(a fu b) = log a + log b$ and $log(a^n) = n log a$.] <prop-lg>
#leanfor("lg_fu", "lg_zpow", "lg_inj", "lg_surj")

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
  caption: [The logarithm unrolls the tripod into three parallel lines, one for each sign, placing each number at the logarithm of its magnitude. Fusion adds positions and adds line numbers: for $-2 fu |3$, $ln 2 + ln 3 = ln 6$ and $1 + 2 = 0$, so the result is $+6$.],
)

== Exponent pairs

An integer exponent does two things at once: $a^n = (n sg, m^n)$ multiplies the sign by $n$ modulo $3$ and raises the magnitude to the power $n$. The same is true on the real line modulo $2$, and it explains why $(-2)^x$ has no sensible real value for most real $x$: the sign would require $x$ modulo $2$, and a real number has no residue modulo $2$. On the tripod the difficulty can be resolved by letting two separate numbers do the two jobs, one acting on the sign and one on the magnitude. In terms of the logarithm, $log(a^n) = n log a$ multiplies both components of $(sg, ln m)$ by the same integer $n$; an exponent pair multiplies them by different amounts.

#definition(name: [Exponent pairs])[For $a = (sg, m) eq.not 0$, $k in ZZ_3$ and $x in RR$, let $a^((k, x)) = (k sg, m^x)$. Equivalently, $log(a^((k, x))) = (k sg, x ln m)$.] <def-epow>
#leanfor("epow")

The exponent pairs form the ring $ZZ_3 times RR$ under componentwise operations. An integer $n$ corresponds to the pair $(n mod 3, n)$, and $a^((n mod 3, n)) = a^n$. The laws of exponents hold for pairs, and every value lies on the tripod. #lean("zpow_eq_epow", "epow_add", "epow_mul", "fu_epow", "epow_size") Some familiar maps are exponent pairs: #lean("mirror_eq_epow", "inv_eq_epow", "sqrt_eq_epow")

#align(center, text(size: 0.9em, table(
  columns: 3, inset: 5pt, align: (center, left, center),
  table.header([*pair*], [*map*], [*value at* $-2$]),
  [$(1, 1)$], [the identity], [$-2$],
  [$(0, 1)$], [the magnitude, placed on the ray of $+$], [$+2$],
  [$(2, 1)$], [the mirror $a |-> overline(a)$], [$|2$],
  [$(2, -1)$], [the inverse], [$|1 slash 2$],
  [$(2, 1 slash 2)$], [the square root], [$|sqrt(2)$],
  [$(2, 2)$], [squaring (the integer $2$)], [$|4$],
)))

*Fractional exponents.* The exponent $1 slash 2$ is the pair $(2, 1 slash 2)$, since $(2, 1 slash 2) dot (2, 2) = (1, 1)$. It gives the square root, which is unique: squaring permutes the signs, so no two numbers have the same square (Bravodius @bravo). #lean("sqrt", "sqrt_sq", "sqrt_unique") The exponent $1 slash 3$, on the other hand, has no pair: the integer $3$ corresponds to $(0, 3)$, and $(0, 3) dot (k, x)$ has first component $0$, never $1$. In general an integer $n$ is invertible as an exponent if and only if $3 divides.not n$. #lean("exponent_unit_iff") This is the exponent-side form of the fact that $-1$ and $|1$ have no cube roots on the tripod. #lean("no_cube_root") A single real number cannot serve as an exponent off the ray of $+$. #lean("no_real_exponential")

#remark[Olivia Maxwell @olivia defines _scalar powers_ $a^(p slash q)$ for rationals $p slash q$ in lowest terms with $3 divides.not q$, multiplying the sign by $p q^(-1)$ modulo $3$. These are the exponent pairs $(p q^(-1) mod 3, p slash q)$, and the map $p slash q |-> (p q^(-1) mod 3, p slash q)$ is a ring homomorphism from this ring of rationals into $ZZ_3 times RR$. Her observation that $(|3)^(0.4999999999)$, $(|3)^(0.5)$ and $(|3)^(0.5000000001)$ lie on three different rays reflects the discontinuity of this homomorphism, which @thm-no-size-sign below shows to be unavoidable.]

== Which maps are powers?

A power map $a |-> a^e$ should satisfy $(a fu b)^e = a^e fu b^e$. Through the logarithm, such a map is an additive map from $ZZ_3 times RR$ to itself, and an additive map between products consists of four components:

- from signs to signs: multiplication by some $k in ZZ_3$;
- from magnitudes to magnitudes: if continuous, multiplication by some $x in RR$;
- from signs to magnitudes: only $0$, because $3 v = 0$ forces $v = 0$ in $RR$;
- from magnitudes to signs: only $0$, by the following theorem.

#theorem[Every additive map from $(RR, +)$ to $ZZ_3$ is zero. The same holds with $ZZ_3$ replaced by any finite abelian group.] <thm-no-size-sign>
#leanfor("no_size_to_sign")

#proof[
  + Let $g$ be additive and $x in RR$.
  + Write $x = 3 dot (x slash 3)$. Additivity gives $g(x) = g(x slash 3) + g(x slash 3) + g(x slash 3) = 3 g(x slash 3)$.
  + In $ZZ_3$, three times any element is $0$. So $g(x) = 0$.
  + For a finite group of order $N$, write $x = N dot (x slash N)$ and use that $N$ times any element is the identity.
]

The continuous power maps are therefore exactly the exponent pairs, and every power map sends positive numbers to positive numbers. #lean("power_keeps_positive") In the first component, fusion adds signs and powers multiply them, so the signs carry the structure of the field $FF_3 = ZZ_3$:

#align(center, labelled[the sign of $a^n$][#table(
  columns: (24pt,) * 4, rows: (24pt,) * 4, align: center + horizon,
  [$n$], ..signs,
  ..range(3).map(n => ([$#n$],) + range(3).map(s => signcell(mod3(n * s)))).flatten(),
)])

// =====================================================================================================
= There is no exponential function <walls>

On the real line, the exponential function turns addition into multiplication. On the tripod, a map turning combination into fusion would be a homomorphism from the magma $(T, cm)$ to the group $(T^times, fu)$. The following theorem shows that no non-trivial homomorphism from $(T, cm)$ to any group exists.

#theorem(name: [No homomorphism to a group])[
  Let $G$ be a group and $f : T -> G$ a map with $f(x cm y) = f(x) f(y)$ for all $x, y in T$. Then $f$ is constant, equal to the identity element of $G$.
] <thm-no-hom>
#leanfor("cm_hom_trivial")

#proof[
  + Let $e$ be the identity of $G$. Then $f(0) = f(0 cm 0) = f(0)^2$, so $f(0) = e$.
  + Fix $m > 0$. Any two of $+m$, $-m$, $|m$ combine to $0$, so $f(+m) f(-m) = f(+m) f(|m) = f(-m) f(|m) = e$.
  + The first two equations show that $f(-m)$ and $f(|m)$ are both inverse to $f(+m)$, so they are equal.
  + The third equation then gives $f(-m)^2 = e$. By the symmetry of the argument among the three signs, every value of $f$ squares to $e$.
  + Every number is a combination of a number with itself: $(sg, m) = (sg, m slash 2) cm (sg, m slash 2)$.
  + Hence $f(sg, m) = f(sg, m slash 2)^2 = e$, by step 4.
]

In particular, the only map turning combination into fusion is the constant map with value $+1$. #lean("no_exponential") In algebraic terms, the group completion of $(T, cm)$ is trivial. Exponents must therefore come from a group, and the natural one is $ZZ_3 times RR$, the group of exponent pairs. A series definition of the exponential nevertheless survives in a modified form, using the flat sum (@flatexp).

#remark[@thm-no-size-sign uses the fact that there are only finitely many signs. If the signs fill a whole circle, magnitudes can be sent to signs continuously; that is the setting of $pi$, of Euler's formula and of expressions such as $2^(|1)$, which belong to the planar system (`planar.typ`).]

// =====================================================================================================
#part("II", [Further out], [More signs and their symmetries, the golden and plastic numbers, the flat exponential, and the arithmetic of sign tables.])

*The thread of Part II.* Signs add like $ZZ_3$, so the power $x |-> x^n$ multiplies every sign by $n$, and whether it can be undone depends only on whether $n$ is a unit modulo $3$. Write $n = 3^v w$ with $3 divides.not w$. The factor $w$ only relabels the signs, and the factor $3^v$ carries all the difficulty: on the tripod an $n$-th root is unique when $v = 0$, and otherwise it exists only for numbers on the ray of $+$ (@prop-roots). The prime $3$ therefore plays the part that $2$ plays on the real line, where $-1$ has no square root. Part II follows this observation in four directions.

+ _Removing the obstruction._ Adjoining the cube roots of $-1$ gives nine signs, and repeating the construction gives the tower of signs $ZZ(3^infinity)$ (@eta). In the tower every nonzero number has exactly $3^v$ $n$-th roots (@prop-tower-roots).
+ _The other primes as symmetries._ Multiplication of signs by a number prime to $3$ is a symmetry of every level (@thm-hedgehog-aut), and each prime $p eq.not 3$ names one, its Frobenius element (@sec-primes). The prime $3$ is the only ramified prime, and cubing is the only power map by a prime that is not a symmetry (@prop-ramified, @fig-tower-729).
+ _Equations._ The solutions of the golden and plastic equations with any constant split into a condition on the sign, a congruence such as $k s = sg_c$ in $ZZ_N$, and an equation for the magnitude (@thm-any-constant). Whether these congruences can be solved depends on the common factors of $N$ with $k$ and with $k - 1$.
+ _What is open._ @equations collects the equations solved so far and asks whether the primes dividing the number of signs control solvability in general.

= Nine signs and the Prüfer group <eta>

== Cube roots of $-1$

On the real line every nonzero square is positive, so a square root of $-1$ requires a new number, $i$. On the tripod every cube lies on the ray of $+$ (@powers), so by the same reasoning a cube root of $-1$ requires a new number. #lean("sqrt_unique", "cube_sign", "no_cube_root") Bravodius made this observation on 5 December 2026 @bravo:

#block(inset: (left: 1.2em), stroke: (left: 1pt + luma(170)), text(size: 0.92em)[
_Squares are invertible in pleccative because $++ = +$, $-- = |$, $|| = -$. [...] However, cube roots are not invertible because $+++ = +$, $--- = +$, $||| = +$. [...] The only sign that maintains its original self when cubed is $+$, so $root(3, +1) = +1$. However, the other two aren't so lucky, becoming imaginary: $root(3, -1) = eta$, $root(3, |1) = mu$._])

Adjoining $i$ to the real line turns two signs into four, the quarter turns. Adjoining $eta$ to the tripod turns three signs into nine (@fig-nine). In terms of separation, $x^3 = -1$ or $x^3 = |1$ says that $x^3 cm +1 = 0$, that is, $x^3 in 0 se +1$, and this equation has no solution on the tripod (@se-rules). Adjoining $eta$ also makes the plastic equation with constant $-1$ solvable; @sec-constant shows that its solutions are the numbers of magnitude $kappa$ on the rays of $eta$, $-eta$ and $|eta$.

#figure(
  grid(columns: 4, column-gutter: 0.2em, align: center + horizon,
    labelled[two signs][#rays(2, size: 105, len: 30, start: 0deg, col: k => (COL.at(0), COL.at(1)).at(k), lab: k => ($+1$, $-1$).at(k))],
    labelled[with $i$: four][#rays(4, size: 105, len: 30, start: 0deg, col: k => (COL.at(0), luma(120), COL.at(1), luma(120)).at(k), lab: k => ($+1$, $i$, $-1$, $-i$).at(k))],
    labelled[three signs][#rays(3, size: 105, len: 30, col: k => COL.at(k), lab: k => ($+1$, $-1$, $|1$).at(k))],
    labelled[with $eta$: nine][#rays(9, size: 105, len: 30, col: k => ninecol(k), lab: k => [], thick: k => if calc.rem(k, 3) == 0 { 2pt } else { 0.9pt })],
  ),
  caption: [A square root of $-1$ turns two signs into four; a cube root of $-1$ turns three signs into nine. The original signs are drawn thick.],
) <fig-nine>

== The nine signs

Since $eta^3 = -1$, the sign of $eta$ must be one third of the sign of $-1$. Measured in units of the original signs, the nine signs are therefore $0, 1 slash 3, 2 slash 3, dots, 8 slash 3$ modulo $3$; multiplying by $3$, they form $ZZ_9$, which is how the Lean file represents them. Fusion still adds signs and multiplies magnitudes, and $ZZ_3$ sits inside $ZZ_9$ as the multiples of $3$. #lean("Sign9", "toNine", "toNine_add", "eta", "mu") The notation $sg x$ of @fusion extends: $-eta$ means $-1 fu eta$ and $|eta$ means $|1 fu eta$.

#align(center, text(size: 0.85em, table(columns: 10, inset: 4pt, align: center,
  [sign], ..([$0$], [$1/3$], [$2/3$], [$1$], [$4/3$], [$5/3$], [$2$], [$7/3$], [$8/3$]),
  [name], ..range(9).map(k => table.cell(fill: ninecol(k).lighten(80%))[#ninename.at(k)]),
)))

The powers $x^1, dots, x^9$ of the nine units, that is, the nine numbers of magnitude $1$ (rows: the units; columns: the powers):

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

The row of $eta$ shows $eta^2 = mu$, $eta^3 = -1$, $eta^4 = -eta$ and $eta^6 = |1 = mu^3$, and $eta^9 = +1$ with no smaller positive power equal to $+1$. These confirm the computations of Bravodius and luna. #lean("eta_cube", "mu_cube", "mu_eq_eta_sq", "eta_four", "eta_five", "eta_six", "eta_order") Since the $n$-th power multiplies the sign by $n$ in $ZZ_9$, the table can be read as follows.

- The columns $x^2, x^4, x^5, x^7, x^8$ permute the nine units, so every number with nine signs has a unique square root, a unique fifth root, and so on.
- The columns $x^3$ and $x^6$ map three signs to one, onto the original rays, so cube roots come in threes; in particular $-1$ has the three cube roots $eta$, $-eta$ and $|eta$, and the choice of $eta$ among them is a convention, as is the choice of $i$ rather than $-i$. #lean("cube_roots_of_mOne") The cube of every number with nine signs lies on an original ray. #lean("cube_on_axes")
- The equation $x^n = +1$ has $gcd(n, 9)$ solutions among the nine units. For instance, there are no new fourth roots of unity. #lean("fourth_roots_of_one")

Two identities proposed on the server are false: $eta^2$ is $mu$, of sign $2 slash 3$, not $|1$ (it is $eta^6$ that equals $|1$); and $mu^2 = eta^4 = -eta$, not $eta$. #lean("mu_sq")

== The Prüfer group <sec-prufer>

The number $eta$ has no cube root among the nine signs, #lean("eta_no_cube_root") so the construction can be repeated, giving $27$ signs, then $81$, and so on. We call the sequence of groups of $3$, $9$, $27$, $dots$ signs, each contained in the next, the _tower of signs_, and the group of $3^n$ signs its _level_ $n$ (@fig-tower). Square roots cause no difficulty at any level. #lean("nine_sq_inj")

#figure(
  grid(columns: 4, column-gutter: 0.4em, align: center + horizon,
    labelled[$3$ signs][#rays(3, size: 95, len: 36, col: k => COL.at(k))],
    labelled[$9$ signs][#rays(9, size: 95, len: 36, col: k => ninecol(k), thick: k => if calc.rem(k, 3) == 0 { 2pt } else { 0.8pt })],
    labelled[$27$ signs][#rays(27, size: 95, len: 36, col: k => if calc.rem(k, 9) == 0 { COL.at(calc.quo(k, 9)) } else if calc.rem(k, 3) == 0 { luma(120) } else { luma(190) }, thick: k => if calc.rem(k, 9) == 0 { 2pt } else { 0.6pt })],
    labelled[$81$ signs][#rays(81, size: 95, len: 36, col: k => if calc.rem(k, 27) == 0 { COL.at(calc.quo(k, 27)) } else { luma(200) }, thick: k => if calc.rem(k, 27) == 0 { 2pt } else { 0.4pt })],
  ),
  caption: [The first four levels of the tower of signs. Each level keeps the previous one and adds two new rays between each pair of neighbours.],
) <fig-tower>

The union of all levels is the _Prüfer $3$-group_ $ZZ(3^infinity)$ @prufer: the group of fractions of a full turn whose denominator is a power of $3$. The following facts are standard @fuchs; they are not formalised in our Lean file.

+ $ZZ(3^infinity)$ is divisible: every sign has an $n$-th root for every $n >= 1$, and it is the smallest group of signs containing $+$, $-$, $|$ with this property. Every sign has exactly three cube roots.
+ Half a turn is never a sign, since $1 slash 2$ does not have a power of $3$ as its denominator. So neither the real $-1$ nor $i$ appears at any level; the group is dense in the circle, but it is not the circle.
+ The endomorphisms of $ZZ(3^infinity)$ are the multiplications by $3$-adic integers. In $ZZ(3^infinity)$, exponent pairs therefore become pairs consisting of a $3$-adic integer and a real number.
+ @thm-no-size-sign used a finite group of signs. In $ZZ(3^infinity)$ there is no such bound, and additive maps from $RR$ to $ZZ(3^infinity)$ do exist; but all of them require the axiom of choice, and every measurable one, in particular every continuous one, is zero. Powers of positive numbers therefore remain positive.

The number of roots in the tower follows from these facts, and it shows again that only the prime $3$ matters.

#proposition(name: [Roots in the tower])[
  Let $n = 3^v w$ with $3 divides.not w$. When the signs are the whole tower $ZZ(3^infinity)$, every nonzero number has exactly $3^v$ $n$-th roots, all of the same magnitude.
] <prop-tower-roots>

#proof[
  + As in @prop-roots, the $n$-th roots of $(tau, a)$ are the numbers $(sg, a^(1 slash n))$ with $n sg = tau$, now with $sg$ and $tau$ in $ZZ(3^infinity)$.
  + Every sign lies in some level $ZZ_(3^j)$, and $w$ is a unit modulo $3^j$. So multiplication by $w$ is a bijection of each level, and hence of $ZZ(3^infinity)$.
  + It therefore suffices to count the solutions of $3^v sg = tau'$, where $tau'$ is the unique sign with $w tau' = tau$.
  + Since $ZZ(3^infinity)$ is divisible, there is a solution $sg_0$.
  + The solutions are the signs $sg_0 + z$ with $3^v z = 0$. These $z$ are the fractions of a turn with denominator dividing $3^v$, the $3^v$ signs of level $v$.
]

@fig-tower-729 shows level $6$ of the tower, with $3^6 = 729$ signs, and three power maps on it. Each sign $sg$ is drawn at the fraction $sg slash 729$ of a turn, and the power $x |-> x^n$ sends the ray of $sg$ to the ray of $n sg$. For $n = 2$ and $n = 7$ this is a bijection of the signs, so the chords in panels (b) and (d) join each sign to exactly one other. Squaring exchanges $-1$ and $|1$. The seventh power fixes all three of them, since $7 equiv 1$ modulo $3$, and moves only the newer signs. Cubing sends exactly three signs to each of the $243$ signs of level $5$ and below, and no sign to any of the $486$ signs that first appear at level $6$: the chords of panel (c) leave every sign but arrive only at the older ones. Those $486$ signs have their cube roots at level $7$. The two envelopes in (b) and (c) are the curves known as the cardioid and the nephroid, the envelopes of the chords $sg |-> n sg$ on a circle for $n = 2$ and $n = 3$.

For a negative exponent the envelope lies outside the circle. Since $3 divides.not 2$, the map $x |-> x^(-2)$ is again a symmetry of the signs, and the lines through $sg$ and $-2 sg$ are the tangent lines of a _deltoid_, the curve with three cusps traced by a point of a circle of radius $1$ rolling inside a circle of radius $3$ (panel (e)). The circle of signs is the inscribed circle of the deltoid and touches it at the three signs fixed by $x |-> x^(-2)$, which are $+1$, $-1$ and $|1$. Each tangent line meets the deltoid in a segment of the same length $4$, and as $sg$ runs round the circle these segments turn through every direction. This is the classical example of the needle problem of Kakeya @kakeya: a needle of length $4$ can be turned all the way round inside the deltoid, and Kakeya asked whether a smaller region would do; Besicovitch showed that the area can be made as small as desired @besicovitch. For $n = -1$ the chords are all parallel, since on the signs $x |-> x^(-1)$ acts as the mirror $sg |-> -sg$ (panel (f)).

#figure(image("figures/tower/tower-729.png", width: 100%),
  caption: [The $729$ signs of level $6$ of the tower. (a) Each sign drawn as a ray, shorter and thinner the later its level: the tripod (red, blue, green), level $2$ with $eta$ and $mu$ (purple), and levels $3$ (orange), $4$ (teal), $5$ and $6$ (grey). (b)–(d) The chord from each sign $sg$ to $n sg$, for $n = 2$, $3$ and $7$, coloured by the level of $sg$. Squaring and the seventh power permute the signs. Cubing is three to one, and its chords end only on the signs of level $5$ and below. (e) For $n = -2$ the lines through $sg$ and $-2 sg$ are tangent to a deltoid (black) around the circle of signs, and each meets it in a segment of length $4$. (f) For $n = -1$ the chords are parallel: on the signs, $x |-> x^(-1)$ is the mirror. Drawn by `tools/tower_729.py`.]
) <fig-tower-729>

#remark(name: [combination with nine rays])[The Onze-Hong description of combination as twice the midpoint (@prop-mid) makes sense for any number of rays. With nine rays it is given by @def-cm unchanged, fusion distributes over it, and the middle-weight criterion holds unchanged, since the proof of @thm-middle never uses the number of rays (this was also checked on 100,000 random triples). The cost is that $eta$ cancels $+1$ although their rays are only $40 degree$ apart. In the same way $eta cm mu = 0$, since both have magnitude $1$ and lie on different rays, whereas $eta fu mu = eta^3 = -1$. Combination never produces a new sign: its result lies on the ray of one of its arguments or is $0$. Signs add only under fusion. The alternative, numbers $a + b eta + c eta^2$ off the rays, is planar. A third possibility is the cone of Elisia V. @elisia: three Euclidean half-planes glued along their edges into a cone of total angle $3 pi$, so that any two of the original rays meet at a straight angle. Combination is again twice the midpoint of the shortest path, so it agrees with @def-cm on the tripod, but every direction in between is available. The nine signs become nine directions a sixth of a straight angle apart, and $eta$ no longer cancels $+1$: their combination is a vector sum within one half-plane. In Elisia's notation the letter $mu$ denotes a cube root of $-1$, the number called $eta$ here.]

== Symmetries of the tower of signs <sec-galois>

When we named $eta$, we said that the choice among the three cube roots of $-1$ is a convention, as is the choice of $i$ rather than $-i$. For $i$ there is a reason behind the convention: complex conjugation exchanges $i$ and $-i$ and respects all of arithmetic, so no statement about the complex numbers can tell them apart. Is there a symmetry of the nine signs that fixes $-1$ and moves $eta$? The mirror cannot be it, since it exchanges $-1$ and $|1$. This section shows that such symmetries exist, and determines all symmetries at every level of the tower. They are the Galois groups of the cyclotomic fields, and the mirror is complex conjugation.

As in @prop-aut, a _symmetry_ (or automorphism) is a way of relabelling all numbers, one to one, so that every true equation involving combination and fusion stays true after relabelling. The mirror is an example: exchanging $-$ and $|$ everywhere turns $+5 cm |7 = |2$ into $+5 cm -7 = -2$, which is again true.

Throughout, $T_N$ denotes the hedgehog with $N >= 2$ rays: $0$, or a sign in $ZZ_N$ with a positive magnitude. Combination is given by @def-cm unchanged, as in the remark above, and fusion adds signs modulo $N$ and multiplies magnitudes. For $N = 3$ this is $T$, and for $N = 3^n$ it is level $n$ of the tower, with $eta$ of sign $1$ and $-1$, $|1$ of signs $3$, $6$ when $N = 9$. Automorphisms are defined as in @prop-aut, and the exponent pairs of @def-epow make sense with $k in ZZ_N$: $(sg, m)^((k, x)) = (k sg, m^x)$.

#theorem(name: [Symmetries of the hedgehog])[
  The automorphisms of $(T_N, cm, fu)$ are exactly the maps $a |-> a^((u, 1))$ for the units $u$ of $ZZ_N$, and different units give different automorphisms. So the automorphism group is isomorphic to the group of units $ZZ_N^times$. More precisely, a power map $a |-> a^((k, x))$ respects combination if and only if $k$ is a unit and $x = 1$.
] <thm-hedgehog-aut>

#proof[
  #case[Units give automorphisms][
    + Multiplying signs by $u$ respects fusion, since $u (sg + tau) = u sg + u tau$.
    + Combination depends only on the magnitudes and on whether the two signs are equal (@def-cm). Multiplication by a unit is injective, so $u sg = u tau$ exactly when $sg = tau$, and the map respects combination.
    + The map is a bijection, with inverse given by $u^(-1)$.
  ]
  #case[There are no others][
    + Let $f$ be an automorphism. As in @prop-aut, $f(+1) = +1$ and $f(0) = 0$.
    + The $N$-th powers are exactly the numbers on the ray of $+$, together with $0$, since $(sg, m)^N = (N sg, m^N) = (0, m^N)$. So $f$ maps the ray of $+$ onto itself.
    + As in @prop-aut, $f$ fixes the ray of $+$ pointwise; that argument used only the ray of $+$.
    + $f((sg, 1))^N = f((sg, 1)^N) = f(+1) = +1$, so $f((sg, 1))$ has magnitude $1$. Write it $(sigma(sg), 1)$.
    + Because $f$ respects fusion, $sigma$ is additive, so $sigma(sg) = u sg$ with $u = sigma(1)$. Because $f$ is injective, so is $sigma$.
    + An injective map of the finite set $ZZ_N$ is onto, so $u v = 1$ for some $v$, and $u$ is a unit.
    + Finally $f((sg, m)) = f((sg, 1) fu (+m)) = (u sg, 1) fu (+m) = (u sg, m)$.
  ]
  #case[Power maps][
    + Suppose that $a |-> a^((k, x))$ respects combination. From $+1 cm +1 = +2$ we get $2^x = 2$, so $x = 1$.
    + If $k$ is not a unit, multiplication by $k$ is not injective on the finite set $ZZ_N$, so $k sg = k tau$ for some signs $sg eq.not tau$.
    + Then $(sg, 1) cm (tau, 1) = 0$, whose image is $0$. But the images of $(sg, 1)$ and $(tau, 1)$ are equal, and their combination is $(k sg, 2) eq.not 0$. So $k$ is a unit.
    + Conversely, for a unit $k$ and $x = 1$ the map is one of the automorphisms above.
  ]
]

The theorem, including the power-map criterion, and the corollary below are proved for every $N$ in the companion file `lean/Hedgehog.lean` (`isAut_iff`, `autEquivUnits`, `epow_cm_iff`, `eta_conjugate`, `orbits_nine`); see @cert. The number of units of $ZZ_(3^n)$ is $2 dot 3^(n - 1)$, which gives the following counts (`card_three`, `card_tower`):

#align(center, text(size: 0.9em, table(columns: 5, inset: 5pt, align: center,
  [*level*], [$1$], [$2$], [$3$], [$n$],
  [*rays*], [$3$], [$9$], [$27$], [$3^n$],
  [*symmetries*], [$2$], [$6$], [$18$], [$2 dot 3^(n - 1)$],
)))

For three rays the units of $ZZ_3$ are $1$ and $2 = -1$, the identity and the mirror, and @prop-aut is recovered. For nine rays the units of $ZZ_9$ are $1, 2, 4, 5, 7, 8$. The symmetry with $u = 2$ doubles every sign: it sends $eta$ (sign $1$) to the sign $2$, the sign $3$ of $-1$ to the sign $6$ of $|1$, and the sign $6$ back to $12 equiv 3$. On the original rays it is the mirror. With nine rays there are four new symmetries, and one of them answers the opening question.

#corollary(name: [$eta$ is a convention])[
  On nine rays, $a |-> a^((4, 1))$ is an automorphism that fixes every number on the three original rays and sends $eta |-> -eta |-> |eta |-> eta$. Under the six automorphisms the nine signs fall into three classes: $+$ alone; $-$ and $|$; and the six new signs.
] <cor-eta>

#proof[
  + The unit $4$ of $ZZ_9$ fixes the multiples of $3$: $4 dot 3 = 12 equiv 3$ and $4 dot 6 = 24 equiv 6$ modulo $9$. So $a |-> a^((4, 1))$ fixes every number on the original rays.
  + $4 dot 1 = 4$, $4 dot 4 = 16 equiv 7$ and $4 dot 7 = 28 equiv 1$ modulo $9$. These are the signs of $eta$, $-eta$, $|eta$, so $eta |-> -eta |-> |eta |-> eta$.
  + For the classes, multiply each sign by the six units $1, 2, 4, 5, 7, 8$. The sign $0$ gives only $0$; the sign $3$ gives the signs $3$ and $6$; and the sign $1$ gives all six signs prime to $3$.
]

So any statement about combination and fusion that is true of $eta$, and otherwise mentions only numbers on the original rays, is also true of $-eta$ and $|eta$. The same holds at every level: in a cyclic group, the units act transitively on the elements of each order @fuchs, so two signs of $ZZ(3^infinity)$ are exchanged by some symmetry exactly when they first appear at the same level. The level at which a sign appears is the only thing the arithmetic can see about it.

*Galois groups.* The group $ZZ_N^times$ has a classical interpretation. A _field_ is a system of numbers closed under addition, subtraction, multiplication and division by nonzero numbers, such as the rational numbers $QQ$. Let $zeta$ be a primitive $N$-th root of unity in $CC$, that is, a complex number with $zeta^N = 1$ and no smaller power equal to $1$, and let $QQ(zeta)$ be the smallest field containing the rationals and $zeta$. A symmetry of this field that fixes every rational number must send $zeta$ to another primitive $N$-th root of unity, and this choice determines it. The symmetries are exactly the maps $zeta |-> zeta^u$ for the units $u$ of $ZZ_N$, and they form a group isomorphic to $ZZ_N^times$, the _Galois group_ of $QQ(zeta)$ over $QQ$ @washington. If the sign $k$ is identified with $zeta^k$, the symmetry $a |-> a^((u, 1))$ acts on signs exactly as the Galois automorphism $zeta |-> zeta^u$ acts on roots of unity. The automorphism group of $T_N$ is therefore isomorphic to this Galois group (`autEquivGal`, using the cyclotomic fields of Mathlib @mathlib). For $N = 3$ the field is $QQ(omega)$ with $omega = e^(2 pi i slash 3)$, the field of the planar companion, and its nontrivial automorphism sends $omega$ to $omega^2 = overline(omega)$: the mirror _is_ complex conjugation.

*All levels together.* A symmetry of $ZZ(3^infinity)$, the union of all levels, restricts to a symmetry of each level, compatibly, so it is given by a sequence of units $u_n in ZZ_(3^n)$ with $u_(n+1) equiv u_n$ modulo $3^n$, that is, by a unit $u$ of the $3$-adic integers $hat(ZZ)_3$. A _$3$-adic integer_ is exactly such a compatible sequence of residues modulo $3, 9, 27, dots$; we write $hat(ZZ)_3$ for them, to distinguish them from the group $ZZ_3$ of three signs. Every ordinary integer gives one, and so do some fractions: $-1 slash 2$ corresponds to the residues $1, 4, 13, 40, dots$, since $2 dot 1 equiv -1$ modulo $3$, $2 dot 4 equiv -1$ modulo $9$, $2 dot 13 equiv -1$ modulo $27$, and $2 dot 40 equiv -1$ modulo $81$. A $3$-adic integer is a unit when its residue modulo $3$ is not $0$. The group of $3$-adic units splits as
$
hat(ZZ)_3^times = {plus.minus 1} times (1 + 3 hat(ZZ)_3).
$
The factor ${plus.minus 1}$ is the mirror, extended to every level as $sg |-> -sg$. The factor $1 + 3 hat(ZZ)_3$ consists of the symmetries with $u equiv 1$ modulo $3$, which are invisible on the original rays; the symmetry of @cor-eta is one of them. Concretely, $u = 1 + 3 k$ acts by fusing each number with a power of its own unit: $a |-> a fu (sg_a, 1)^(3 k)$. As a group, $1 + 3 hat(ZZ)_3$ is isomorphic to $hat(ZZ)_3$ itself, and it is the Galois group of the union of the fields $QQ(zeta_(3^n))$ over $QQ(omega)$, the _cyclotomic $hat(ZZ)_3$-extension_ with which Iwasawa theory begins @washington. It is the same $hat(ZZ)_3$ that appears in the facts above, where the endomorphisms of $ZZ(3^infinity)$ are the multiplications by $3$-adic integers. Every such endomorphism respects fusion, and @thm-hedgehog-aut says that the ones that also respect combination are exactly the invertible ones. Cubing, for instance, is an endomorphism of fusion but not a symmetry.

*The action of the Galois group.* So far the symmetries of the signs and the Galois groups have been shown to be isomorphic groups. More is true: the Galois groups act on the signs, and this action produces all the symmetries of every level at once. An automorphism $g$ of the field $overline(QQ)$ of algebraic numbers sends every $3$-power root of unity $zeta$ to a power $zeta^(chi(g))$, the same power for all of them, where $chi(g)$ is a $3$-adic unit, the _cyclotomic character_ of $g$ @washington. It records how $g$ turns the roots of unity. Identify the sign $k$ at level $n$ with $zeta_(3^n)^k$. Then $g$ acts on the signs of every level by $a |-> a^((chi(g), 1))$, which is one of the symmetries of @thm-hedgehog-aut. Conversely, every symmetry of every level arises from some $g$, because the cyclotomic polynomials are irreducible. In the language of number theory, the tower of signs with its symmetries is the Galois module $mu_(3^infinity)$ of $3$-power roots of unity. In particular, prime numbers act on the signs, as we now explain.

*Primes as symmetries.* Each prime $p eq.not 3$ has a _Frobenius element_ in the Galois group. It is the symmetry that, modulo $p$, looks like raising every number to the $p$-th power; by Fermat's little theorem, $a^p equiv a$ modulo $p$, so it fixes the ordinary integers, as a Galois symmetry must. On roots of unity it is $zeta |-> zeta^p$, so it acts on the signs of every level by multiplying each sign by $p$: it is the symmetry $a |-> a^((p, 1))$, the $p$-th power on the sign with the magnitude kept. We say that $p$ _names_ this symmetry. On the tripod, $p$ names the identity if $p equiv 1$ and the mirror if $p equiv 2$ modulo $3$, and this is exactly whether $p$ splits or stays prime in the planar integers $ZZ[omega]$ of the companion paper. On the nine signs:

#align(center, text(size: 0.9em, table(columns: 7, inset: 5pt, align: center,
  [*symmetry* $u$], [$1$], [$2$], [$4$], [$5$], [$7$], [$8$],
  [*named by*], [$19, 37, 73$], [$2, 11, 29$], [$13, 31, 67$], [$5, 23, 41$], [$7, 43, 61$], [$17, 53, 71$],
  [*$p$ splits into*], [$6$], [$1$], [$2$], [$1$], [$2$], [$3$],
)))

The prime $p$ names the symmetry $u$ with $u equiv p$ modulo $9$: for example $2$, $11$ and $29$ are all $2$ modulo $9$, so they all name the doubling symmetry described above. The table lists the three smallest primes for each symmetry. The last row is the number of prime factors of $p$ in $ZZ[zeta_9]$, the ring of the nine signs drawn in the plane, and it is $6$ divided by the order of the symmetry; this was checked for every prime below $400$ (`notes/sporadic/frobenius.py`). By Dirichlet's theorem on primes in arithmetic progressions, every symmetry at every level is named by infinitely many primes, all symmetries of a level equally often, and every symmetry of $ZZ(3^infinity)$ is a $3$-adic limit of primes. Three earlier observations are instances of this.

- _Doubling is Frobenius at $2$._ The symmetry named by $2$ multiplies signs by $2$; on the real numbers $theta_k = 2 cos(2 pi k slash 9)$ of the nonagon (companion paper) it is the doubling map $x |-> x^2 - 2$, which cycles $theta_1 -> theta_2 -> theta_4$. Since $x^2 - 2 equiv x^2$ modulo $2$, doubling is a lift of the Frobenius at $2$. In general the Chebyshev polynomial $D_p$ with $D_p (2 cos t) = 2 cos p t$ satisfies $D_p (x) equiv x^p$ modulo $p$.
- _Which primes fix $eta$._ A prime $p equiv 1$ modulo $3$ fixes the original rays, and it moves $eta$ by fusing it with $eta^(p - 1) = (-1)^((p - 1) slash 3)$. So $p$ fixes $eta$ exactly when $p equiv 1$ modulo $9$, and the step $(p - 1) slash 3$ modulo $3$ is the cubic residue colour of the sign $-$ modulo $p$ defined in the companion paper. So $p$ fixes $eta$ exactly when $-$ has colour $+$ modulo $p$.
- _The power tables._ The rows of the power table with $3^n$ signs whose index is prime to $3$ (@tables) are the $2 dot 3^(n - 1)$ symmetries, each drawn as its action on the signs; row $p$ is the Frobenius at $p$.

*Why the tripod keeps these symmetries.* In the plane the symmetry of @cor-eta is impossible: it would fix $+1$, $-1$ and $|1$ but move $eta$, at $40 degree$, to $-eta$, at $160 degree$, and the only continuous automorphisms of $CC$ are the identity and complex conjugation. The hedgehog allows it because combination cannot see angles. It asks only whether two signs are equal, which is why $eta$ cancels $+1$ in the remark above, and it is also what lets the whole Galois group act. With three signs the two pictures have the same symmetries; from nine signs on, the hedgehog has more.

== Primes on the tower of signs <sec-primes>

Each prime $p eq.not 3$ names a symmetry of every level of the tower of signs, multiplication of signs by $p$ (@sec-galois). This section draws the correspondence and derives some consequences. The symmetry named by $p$ sends the sign $1$ of level $n$ to the sign $p$, so it is natural to place the prime $p$ on the ray of sign $p$ modulo $3^n$.

#let turnhue(t) = {   // a turn t in [0, 1), coloured between the two nearest original signs
  let s = calc.rem(t * 3, 3)
  let q = calc.floor(s)
  let f = s - q
  color.mix((COL.at(q), (1 - f) * 100%), (COL.at(calc.rem(q + 1, 3)), f * 100%), space: oklab)
}
#let isprime(n) = n > 1 and range(2, n).all(d => d * d > n or calc.rem(n, d) != 0)
#let smallest-prime(u, m) = { let p = u; while not isprime(p) { p += m }; p }

#figure(
  {
    let S = 330                              // box size (pt)
    let c = S / 2
    let L = 128                              // ray length
    let B = 3000                             // primes below B
    let at(k, r) = { let a = 30deg + k * 360deg / 27; ((c + r * calc.cos(a)) * 1pt, (c - r * calc.sin(a)) * 1pt) }
    let ps = range(2, B).filter(isprime).filter(p => p != 3)
    box(width: S * 1pt, height: S * 1pt, {
      for k in range(27) {
        let old = calc.rem(k, 3) == 0
        place(top + left, line(start: at(k, 0), end: at(k, L), stroke: if old { (paint: luma(185), thickness: 0.6pt, dash: "dotted") } else { 0.5pt + turnhue(k / 27).lighten(40%) }))
        let (lx, ly) = at(k, L + 14)
        let lab = if old { text(fill: luma(120), size: 7.5pt, ninename.at(calc.quo(k, 3))) } else { text(fill: turnhue(k / 27).darken(15%), size: 7.5pt, str(smallest-prime(k, 27))) }
        place(top + left, dx: lx - 12pt, dy: ly - 5pt, box(width: 24pt, align(center, lab)))
      }
      for p in ps {
        let k = calc.rem(p, 27)
        let (x, y) = at(k, L * calc.sqrt(p / B))
        place(top + left, dx: x - 1.25pt, dy: y - 1.25pt, circle(radius: 1.25pt, fill: turnhue(k / 27), stroke: none))
      }
      place(top + left, dx: (c - 3.5) * 1pt, dy: (c - 3.5) * 1pt, circle(radius: 3.5pt, fill: white, stroke: 0.8pt + black))
      place(top + left, dx: (c + 4) * 1pt, dy: (c + 2) * 1pt, text(size: 8pt)[$3$])
    })
  },
  caption: [The primes below $3000$ on the hedgehog with $27$ rays: $p$ sits on the ray of sign $p$ modulo $27$, at distance proportional to $sqrt(p)$. Each new ray is labelled with the smallest prime on it. The nine dotted rays of the lower levels carry no primes, and $3$ sits at the centre.],
) <fig-prime-hedgehog>

@fig-prime-hedgehog shows two things. The primes spread evenly over the $18$ newest rays: this is Dirichlet's theorem on primes in arithmetic progressions, and in the language of this paper it says that every symmetry is named equally often. And the rays of the lower levels are empty, apart from the prime $3$ at the centre, because a prime other than $3$ is prime to $3$, so its sign is a unit. This is the same split as in @thm-hedgehog-aut, read off from the power maps.

#proposition(name: [Ramification])[
  For a prime $p$ and $N >= 2$ the power map $a |-> a^p$ of $T_N$, followed by the $p$-th root on magnitudes, is a symmetry exactly when $p$ does not divide $N$, and then it is the symmetry named by $p$. On the levels $N = 3^n$ of the tower of signs, this holds for every prime except $3$, and cubing maps each level onto the level below.
] <prop-ramified>

#proof[
  + Following $a |-> a^p$ by the $p$-th root on magnitudes gives the map $(sg, m) |-> (p sg, m)$, the power map with exponent pair $(p, 1)$.
  + By @thm-hedgehog-aut, it is a symmetry exactly when $p$ is a unit modulo $N$. For a prime $p$ this means $p divides.not N$, and the symmetry is the one named by $p$.
  + For $N = 3^n$, every prime other than $3$ is a unit modulo $N$.
  + Cubing multiplies signs by $3$, which sends the $3^n$ signs of level $n$ onto the $3^(n - 1)$ multiples of $3$, the signs of level $n - 1$.
]

In the field $QQ(zeta_N)$ the primes dividing $N$ are exactly the _ramified_ primes, the ones whose factorisation has a repeated factor @washington, as $3 = -theta^2$ has in the planar integers; at every level of the tower the only one is $3$, since $3$ is a unit times $(1 - zeta_(3^n))^(2 dot 3^(n - 1))$. So a prime ramifies in the tower exactly when its power map is not a symmetry. This is the arithmetic behind two facts of @powers: every cube lies on the ray of $+$, and an integer is invertible as an exponent exactly when $3$ does not divide it.

*The symmetry named by $2$.* The prime $2$ is a primitive root modulo every power of $3$: its order modulo $3^n$ is $2 dot 3^(n - 1)$, because it is $6$ modulo $9$, and an element that generates the units modulo $p^2$ generates them modulo every $p^n$ @irelandrosen. For $81$ signs this is checked in `lean/Hedgehog.lean` (`two_generates_81`). So the symmetry named by $2$, which is the doubling map of the nonagon, generates the symmetry group of every level, and every symmetry of $ZZ(3^infinity)$ is a $3$-adic limit of its powers. Its orbit through $eta$ visits all six new signs of level $2$ in the order $eta, mu, -eta, |mu, |eta, -mu$, and all $2 dot 3^(n - 1)$ new signs of level $n$.

#figure(
  {
    let W = 440
    let gap = W / 18
    let ys = (0, 46, 104, 168)                       // depth of each level (pt)
    let leaf-x = (:)                                  // x of node (n, u)
    let order3 = (1, 2)
    let kids(n, u) = range(3).map(j => u + j * calc.pow(3, n))
    let leaves = ()
    for a in order3 { for b in kids(1, a) { for c in kids(2, b) { leaves.push(c) } } }
    for (i, u) in leaves.enumerate() { leaf-x.insert("3," + str(u), gap * (i + 0.5)) }
    for n in (2, 1) {
      let m = calc.pow(3, n)
      for u in range(1, m) { if calc.rem(u, 3) != 0 {
        let xs = kids(n, u).map(v => leaf-x.at(str(n + 1) + "," + str(v)))
        leaf-x.insert(str(n) + "," + str(u), xs.sum() / 3)
      } }
    }
    let root = W / 2
    box(width: W * 1pt, height: (ys.at(3) + 34) * 1pt, {
      let node(n, u) = (leaf-x.at(str(n) + "," + str(u)), ys.at(n))
      let edge(a, b) = place(top + left, line(start: (a.at(0) * 1pt, (a.at(1) + 9) * 1pt), end: (b.at(0) * 1pt, (b.at(1) - 9) * 1pt), stroke: 0.5pt + luma(150)))
      for a in order3 {
        edge((root, ys.at(0)), node(1, a))
        for b in kids(1, a) { edge(node(1, a), node(2, b)); for cc in kids(2, b) { edge(node(2, b), node(3, cc)) } }
      }
      let dot(x, y, u, m, r) = {
        let ident = calc.rem(u, m) == 1
        place(top + left, dx: (x - r) * 1pt, dy: (y - r) * 1pt, circle(radius: r * 1pt, fill: turnhue(u / m).lighten(25%), stroke: if ident { 1.2pt + black } else { none }))
        place(top + left, dx: (x - 12) * 1pt, dy: (y - 4.5) * 1pt, box(width: 24pt, align(center, text(size: 7.5pt, fill: white, weight: "bold", str(u)))))
      }
      place(top + left, dx: (root - 4) * 1pt, dy: -4pt, circle(radius: 4pt, fill: luma(60)))
      for n in (1, 2, 3) {
        let m = calc.pow(3, n)
        for u in range(1, m) { if calc.rem(u, 3) != 0 {
          let (x, y) = node(n, u)
          dot(x, y, u, m, 8.5)
          if n == 3 { place(top + left, dx: (x - 12) * 1pt, dy: (y + 12) * 1pt, box(width: 24pt, align(center, text(size: 7pt, fill: luma(60), str(smallest-prime(u, 27)))))) }
        } }
      }
      for (n, lab) in ((1, [mod $3$]), (2, [mod $9$]), (3, [mod $27$])) {
        place(top + left, dx: -44pt, dy: (ys.at(n) - 5) * 1pt, text(size: 8pt, fill: luma(90), lab))
      }
    })
  },
  caption: [The symmetries of the first three levels as a tree: each symmetry of level $n$ restricts to the one above it at level $n - 1$. The bottom row gives the smallest prime naming each symmetry of level $3$. The ringed nodes are the identity of each level; the primes naming them are the ones that split completely, $p equiv 1$ modulo $3^n$. A symmetry of the whole tower is an infinite path down this tree.],
) <fig-frob-tree>

*Prime races.* Dirichlet's theorem says that every symmetry is named equally often in the long run, but for finite bounds the counts differ. Chebyshev noticed in 1853 that primes $p equiv 2$ modulo $3$ are usually more numerous than primes $p equiv 1$: the mirror leads the identity. The first prime at which the identity draws ahead is $608 thin 981 thin 813 thin 029$, and under standard conjectures the mirror leads for $99.9%$ of the time on a logarithmic scale @granvillemartin. The same bias appears at every level. The bias favours the symmetries that are not squares, where a symmetry is a _square_ if it is some symmetry applied twice. The squares among the symmetries of level $n$ are exactly the ones with $u equiv 1$ modulo $3$, which fix the original rays. So the primes favour the symmetries that act on the tripod as the mirror (@fig-race).

#figure(image("figures/primes/race.png", width: 100%),
  caption: [Left: the number of primes below $x$ naming the mirror, minus those naming the identity, scaled by $sqrt(x) slash log x$; it stays positive up to $10^8$. Right: the same scaled excess for each of the six symmetries of nine signs. The solid lines, $u = 2, 5, 8$, act on the original rays as the mirror and lie mostly above the dashed ones, $u = 1, 4, 7$ (`tools/prime_figures.py`).],
) <fig-race>

// =====================================================================================================
= The golden and plastic numbers <constants>

Leon asked on the server whether the $n$-th Fibonacci number is $(phi^n - psi^n) slash sqrt(5)$, where $phi = (1 + sqrt(5)) slash 2$ and $psi = (1 - sqrt(5)) slash 2$; over the reals this is Binet's formula. This section asks how much of the theory of the equation $x^2 = x + 1$ survives on the tripod. The answer is that $phi$ survives and $psi$ splits into two numbers; but the triaxial counterpart of the golden equation is the cubic $x^3 = x + 1$ of the plastic number, which has exactly one root on each ray.

== The golden equation

Read $x^2 = x + 1$ with fusion and combination: $x fu x = x cm +1$.

#proposition[On the tripod, the equation $x fu x = x cm +1$ has exactly one solution, $phi = +#num(PHI)$.] <prop-gold>
#leanfor("gold", "gold_sq", "gold_unique")

#proof[
  + $x eq.not 0$, since $0 fu 0 = 0$ but $0 cm +1 = +1$.
  + Write $x = (sg, m)$. Then $x fu x = (2 sg, m^2)$ (@def-fu).
  + If $sg = +$, then $x cm +1 = (+, m + 1)$, and the equation reads $m^2 = m + 1$. Its unique positive solution is $phi$.
  + If $sg eq.not +$, then $x cm +1$ lies on the ray of $sg$ or on the ray of $+$, or is $0$ (@def-cm).
  + But $x fu x$ lies on the ray of $2 sg$, which is $|$ for $sg = -$ and $-$ for $sg = |$: neither the ray of $sg$ nor the ray of $+$.
  + So there is no solution off the ray of $+$, and $phi$ is the only solution.
]

Over the reals the equation also has the root $psi = 1 - phi = -1 slash phi approx -#num(PHI - 1)$, the conjugate of $phi$ that appears in Binet's formula $F_n = (phi^n - psi^n) slash sqrt(5)$. The letter $psi$ is used with this meaning throughout; elsewhere it also denotes the supergolden ratio, the real root of $x^3 = x^2 + 1$, and the reciprocal Fibonacci constant $sum 1 slash F_n$, neither of which appears here. On the tripod, $1 - phi$ is a separation, and since $phi > 1$ it has two values: #lean("psi_two")
$
+1 se phi = {-1 slash phi, |1 slash phi}, quad "where" 1 slash phi = phi - 1 approx #num(PHI - 1).
$
Both values keep the two relations between $phi$ and $psi$: $phi cm psi = +1$, and $phi fu psi$ is an opposite of $+1$. #lean("gold_cm_psi", "gold_fu_psi") Neither solves the golden equation. #lean("psi_not_golden")

== Fibonacci by combination

Define a sequence by $x_(n + 2) = x_(n + 1) cm x_n$. From $x_0 = x_1 = +1$ this is the Fibonacci sequence on the ray of $+$, and the same holds on any ray. #lean("cfib", "cfib_one_one") The powers of $phi$ satisfy the recursion, because fusion distributes over combination: fuse $phi^2 = phi cm +1$ with $phi^n$. #lean("geom_of_root")

With starting values on two different rays, each step is a combination of numbers on different rays, and usually one ray eventually prevails. The golden ratio is exactly the balance point.

#theorem(name: [Balanced seeds])[Starting from $x_0 = +1$ and $x_1 = -1 slash phi$ (or $|1 slash phi$), the sequence alternates between the two rays, and $m_(x_n) = phi^(-n)$:
$
+1, quad -0.618, quad +0.382, quad -0.236, quad +0.146, quad dots
$] <thm-balanced>
#leanfor("cfib_balanced")

#proof[
  + Dividing $phi^2 = phi + 1$ by $phi^(n + 2)$ gives $phi^(-n) = phi^(-n - 1) + phi^(-n - 2)$ for every $n$.
  + Suppose that $x_n$ and $x_(n + 1)$ lie on different rays, with magnitudes $phi^(-n) > phi^(-n - 1)$. Then $x_(n + 2) = x_(n + 1) cm x_n$ lies on the ray of $x_n$, the larger, with magnitude $phi^(-n) - phi^(-n - 1) = phi^(-n - 2)$, by step 1.
  + So $x_(n + 1)$ and $x_(n + 2)$ again lie on different rays, with magnitudes $phi^(-n - 1) > phi^(-n - 2)$.
  + The seeds $x_0 = +1$ and $x_1 = -1 slash phi$ satisfy the assumption of step 2 with $n = 0$. By induction, the terms alternate between the two rays and $m_(x_n) = phi^(-n)$.
]

For any other second starting value on the ray of $-$ the balance tips: below $1 slash phi$ the ray of $+$ prevails, above it the ray of $-$ (computed; @fig-seeds).

#figure(
  grid(columns: 3, column-gutter: 0.6em, align: center + bottom,
    labelled[$x_1 = -0.55$: $+$ prevails][#walk(cfibs((0, 1.0), (1, 0.55), 14), 1, luma(110), unit: 50)],
    labelled[$x_1 = -1 slash phi$: balanced][#walk(cfibs((0, 1.0), (1, PHI - 1), 14), 1, luma(110), unit: 50)],
    labelled[$x_1 = -0.7$: $-$ prevails][#walk(cfibs((0, 1.0), (1, 0.7), 14), 1, luma(110), unit: 50)],
  ),
  caption: [The recursion $x_(n + 2) = x_(n + 1) cm x_n$ from $x_0 = +1$. Only $x_1 = -1 slash phi$ keeps both rays in play, with the terms shrinking to $0$.],
) <fig-seeds>

#remark(name: [Binet's formula])[Let $psi_n$ be the balanced sequence of @thm-balanced. Then $phi^n se psi_n = sqrt(5) F_n$ for every $n >= 1$ and either choice of $psi_1$, where $F_n$ is the $n$-th Fibonacci number. #lean("binet_axes") For even $n$, $psi_n$ lies on the ray of $+$ and the separation subtracts; for odd $n$ it lies on another ray and the separation adds, which reproduces the alternating sign of the real formula. Over the reals $psi_n = psi^n$, because $(-1)^2 = +1$; on the tripod the powers of $-1 slash phi$ visit all three rays, since $-1 fu -1 = |1$, so $psi_n$ is not a power. The two-step alternation of Binet's formula has no fusion power behind it, which suggests that the natural triaxial analogue should be built from cubes. We turn to it now.]

== The plastic number

Over the reals, squaring removes the sign, and the golden equation has one root on each side of $0$. On the tripod it is cubing that removes the sign, so the analogous equation is $x^3 = x cm +1$.

#theorem[The equation $x^3 = x cm +1$ has exactly one solution on each ray: the plastic number $rho approx +#num(RHO)$, with $rho^3 = rho + 1$, on the ray of $+$; and $-kappa$ and $|kappa$, where $kappa approx #num(KAP)$ is the real root of $kappa^3 = 1 - kappa$.] <thm-plastic>
#leanfor("cube_golden_iff", "plastic_exists_unique", "kappa_exists_unique")

This parallels the real case, where $phi^2 = phi + 1$ on the positive side and $abs(psi)^2 = 1 - abs(psi)$ on the negative side. The theorem is the case $N = 3$ of @prop-n-arms below, which gives the proof.

*Why the other rays carry roots.* Cubing multiplies the sign by $3$, which is $0$ in $ZZ_3$, so every cube lies on the ray of $+$. It does not follow that the equation can only be solved on the ray of $+$. The equation requires $x cm +1$ to lie on the ray of $+$ as well, and this can happen when $x$ lies on another ray, provided that $+1$ prevails in the combination, that is, provided that the magnitude of $x$ is less than $1$. For $x = -kappa$ both sides lie on the ray of $+$: the left side is $(-kappa)^3 = +kappa^3$, the right side is $-kappa cm +1 = +(1 - kappa)$, and the equation becomes $kappa^3 = 1 - kappa$. The same holds for $|kappa$. A solution on another ray therefore always has magnitude less than $1$, and its combination with $+1$ is won by $+1$.

*How far the analogy with $psi$ goes.* The roles correspond: $phi$ and $rho$ are the roots on the ray of $+$, of magnitude greater than $1$, and $abs(psi)$ and $kappa$ are the magnitudes of the roots on the other rays, less than $1$ and given by $m^2 = 1 - m$ and $m^3 = 1 - m$. The algebraic relations do not correspond. Over the reals, $psi = 1 - phi = -1 slash phi$, and Vieta's formulas give $phi + psi = 1$ and $phi psi = -1$. On the tripod, $kappa approx #num(KAP)$ differs from $1 slash rho approx #num(1 / RHO)$, and there are no Vieta formulas, since they rest on factoring a polynomial, which needs an associative addition. (The number $1 slash rho$ does appear, as the other-ray root on five rays; see @prop-n-arms.) Note also that $kappa$ solves the real equation $m^3 + m - 1 = 0$. The real equation $x^3 = x - 1$ is a different one: its only real root is $-rho$, since $(-rho)^3 = -(rho + 1)$.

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
    labelled[tripod: $x^2 = x cm +1$ and $+1 se phi$][#doodle(unit: 36, reach: 1, pts: (
      (armxy(0, PHI), $phi$, COL.at(0)), (armxy(1, PHI - 1), $psi$, COL.at(1).lighten(40%)), (armxy(2, PHI - 1), $psi$, COL.at(2).lighten(40%))))],
    labelled[tripod: $x^3 = x cm +1$][#doodle(unit: 40, reach: 1, pts: (
      (armxy(0, RHO), $rho$, COL.at(0)), (armxy(1, KAP), $-kappa$, COL.at(1)), (armxy(2, KAP), $|kappa$, COL.at(2))))],
  ),
  caption: [Left: the golden equation has a root on each side of $0$. Middle: on the tripod it has only $phi$; the pale points are the two values of $+1 se phi$. Right: the cubic equation has exactly one root on every ray.],
)

#remark(name: [deriving $kappa$])[Otoor derived the solutions on the server case by case. Written out, with $x = (sg, m)$:
  + The left side is $x^3 = (3 sg, m^3) = (0, m^3)$, a number on the ray of $+$.
  + _$sg = 0$._ Then $x cm +1 = (0, m + 1)$, and the equation reads $m^3 = m + 1$. Its positive root is $m = rho$, so $x = +rho$.
  + _$sg eq.not 0$ and $m > 1$._ Then $x$ prevails and $x cm +1 = (sg, m - 1)$ lies on another ray than $x^3$. There is no solution.
  + _$sg eq.not 0$ and $m = 1$._ Then $x cm +1 = 0$, while $x^3 = +1$. There is no solution.
  + _$sg eq.not 0$ and $m < 1$._ Then $+1$ prevails and $x cm +1 = (0, 1 - m)$. The equation reads $m^3 = 1 - m$, that is, $m^3 + m - 1 = 0$.
  + The function $m^3 + m - 1$ is increasing, since its derivative $3 m^2 + 1$ is positive, and it takes the values $-1$ at $0$ and $1$ at $1$. So it has exactly one root in $(0, 1)$, and Cardano's formula gives it: $ kappa = root(3, 1/2 + sqrt(31/108)) + root(3, 1/2 - sqrt(31/108)) approx #num(KAP). $
  + Step 5 holds for both signs $sg = 1$ and $sg = 2$, so the solutions are $+rho$, $-kappa$ and $|kappa$.
  A computer algebra system asked to solve $x^3 = x + 1$ returns $rho$ and two complex roots $z$, $overline(z)$. These are not $-kappa$ and $|kappa$: the product of the three roots is $1$, so $rho abs(z)^2 = 1$ and $abs(z) = 1 slash sqrt(rho) approx 0.8688$, and $z$ lies at an angle of about $plus.minus 139.67 degree$, not on the rays at $plus.minus 120 degree$. The roots $-kappa$ and $|kappa$ come from a second real cubic, $m^3 + m - 1 = 0$, produced by step 5, where the larger magnitude decides the sign. The closed forms of all these numbers, and the simplification of the expressions a computer algebra system returns, are collected in @closed-forms.

  Substituting $m = 1 slash y$ in $m^3 + m - 1 = 0$ gives $y^3 = y^2 + 1$. So $1 slash kappa approx #num(1 / KAP)$ is the real root of $y^3 = y^2 + 1$, known as the supergolden ratio, the growth rate of Narayana's sequence $1, 1, 1, 2, 3, 4, 6, 9, 13, dots$ with $y_(n + 3) = y_(n + 2) + y_n$.
]

The sequence belonging to $x^3 = x + 1$ is Padovan's, $x_(n + 3) = x_(n + 1) + x_n$, which runs $1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, dots$. On the tripod the powers of each of the three roots satisfy $x_(n + 3) = x_(n + 1) cm x_n$, by the same argument as for $phi$. #lean("geom_of_root") The powers of $-kappa$ visit $-$, $|$, $+$ in turn while shrinking: they are the triaxial counterpart of the powers of $psi$.

#figure(
  grid(columns: 3, column-gutter: 0.6em, align: center + bottom,
    labelled[$rho^n$ grows on $+$][#walk(range(5).map(n => (0, calc.pow(RHO, n))), 1, COL.at(0), unit: 32, reach: 2, maxr: 3.2)],
    labelled[$(-kappa)^n$ turns one way][#walk(range(12).map(n => (calc.rem(n, 3), calc.pow(KAP, n))), 1, luma(110), unit: 50)],
    labelled[$(|kappa)^n$ turns the other][#walk(range(12).map(n => (calc.rem(2 * n, 3), calc.pow(KAP, n))), 1, luma(110), unit: 50)],
  ),
  caption: [The three solutions of $x_(n + 3) = x_(n + 1) cm x_n$ that are powers, one for each ray.],
)

== Any number of rays

#proposition[On a hedgehog with $N >= 2$ rays, with signs in $ZZ_N$ and fusion defined as before, the equation $x^N = x cm +1$ has exactly one root on every ray: the magnitude $r > 1$ with $r^N = r + 1$ on the ray of $+$, and the magnitude $k < 1$ with $k^N = 1 - k$ on every other ray.] <prop-n-arms>

#proof[
  + $x eq.not 0$, since $0^N = 0$ but $0 cm +1 = +1$.
  + Write $x = (sg, m)$. Then $x^N = (N sg, m^N) = (+, m^N)$: every nonzero $N$-th power lies on the ray of $+$.
  + So a solution needs $x cm +1$ on the ray of $+$ as well.
  + _On the ray of $+$._ Here $x cm +1 = (+, m + 1)$, and the equation reads $m^N = m + 1$. The function $h(m) = m^N - m - 1$ is negative on $(0, 1]$, and increasing and unbounded on $[1, infinity)$, so it has exactly one zero, and that zero exceeds $1$.
  + _On another ray, with $m > 1$._ Here $x cm +1 = (sg, m - 1)$ lies on the ray of $sg$, not of $+$. No solution.
  + _On another ray, with $m = 1$._ Here $x cm +1 = 0 eq.not x^N$. No solution.
  + _On another ray, with $m < 1$._ Here $+1$ prevails, $x cm +1 = (+, 1 - m)$, and the equation reads $m^N = 1 - m$. On $(0, 1)$ the left side increases from $0$ to $1$ and the right side decreases from $1$ to $0$, so there is exactly one solution.
]

Step 7 is the one that is easy to overlook. A number off the ray of $+$ can solve the equation because combining it with $+1$ lands on the ray of $+$ when $+1$ is the larger of the two, and every $N$-th power lands there too.

#{
  let bis(f, lo, hi) = { let (a, b) = (lo, hi); for i in range(60) { let c = (a + b) / 2; if f(a) * f(c) <= 0 { b = c } else { a = c } }; a }
  align(center, text(size: 0.9em, table(columns: 4, inset: 5pt, align: center,
    table.header([*rays* $N$], [*root on* $+$], [*root on the other rays*], [*remark*]),
    ..((2, [$phi$ and $abs(psi)$]), (3, [$rho$ and $kappa$]), (4, []), (5, []), (9, [nine signs])).map(((n, name)) => (
      [$#n$], [$#num(bis(m => calc.pow(m, n) - m - 1, 1, 2), d: 6)$], [$#num(bis(m => calc.pow(m, n) + m - 1, 0, 1), d: 6)$], name)).flatten(),
  )))
}

The roots on the ray of $+$ are in the OEIS @oeis for $N = 3, 4, 5$ (A060006, A060007, A160155) and for $N = 6, dots, 10$ (A230159 to A230163), as is $kappa$ (A263719). The roots on the other rays for $N = 4$ and $5$, namely $0.724492$ and $0.754878$, are A356032 and A075778. The second is $1 slash rho$, the reciprocal of the plastic number, for a reason explained below. The roots on the other rays for $N = 6, dots, 10$, including $0.824301$ for $N = 9$, did not appear there in December 2026 (Appendix B).

*Degrees.* The root on the ray of $+$ is a root of $x^N - x - 1$, which is irreducible over $QQ$ for every $N$ by a theorem of Selmer @selmer, so it is an algebraic number of degree exactly $N$. The root $k$ on the other rays is a root of $x^N + x - 1$. This polynomial is divisible by $x^2 - x + 1$, whose roots are the primitive sixth roots of unity, exactly when $N equiv 5$ modulo $6$: for such a root $zeta$ we have $zeta^N + zeta - 1 = 0$ if and only if $zeta^N = 1 - zeta = zeta^5$. Selmer's theorem shows that the remaining factor is irreducible, so $k$ has degree $N$, or $N - 2$ when $N equiv 5$ modulo $6$. For $N = 5$, the factorisation $x^5 + x - 1 = (x^2 - x + 1)(x^3 + x^2 - 1)$ shows that $k$ is a root of $x^3 + x^2 - 1$, and $(1 slash k)^3 = 1 slash k + 1$: the five-ray root is $1 slash rho$.

*Pisot numbers.* An algebraic integer greater than $1$ whose other conjugates all have absolute value less than $1$ is a _Pisot number_. The golden ratio and the plastic number are both Pisot, and the plastic number is the smallest Pisot number @siegel. For $N >= 4$ the root on the ray of $+$ is smaller than $rho$, since $r^N = r + 1$ forces $r$ to decrease as $N$ grows, so it is not a Pisot number. The two- and three-ray cases are therefore special in a second way. With nine signs, the golden and plastic equations have no roots on the new rays, because the signs cannot match; the equation $x^9 = x cm +1$ reaches all nine.

*Radicals, by way of primes.* The Galois groups of the signs are abelian (@sec-galois). The Galois groups of the magnitudes produced by combination are, by contrast, as large as possible. The Galois group of a polynomial is the group of permutations of its roots that respect every algebraic relation among them. By Galois's theorem, the roots can be written with radicals, that is, built from whole numbers by $+$, $-$, $times$, $div$ and $n$-th roots, exactly when this group is _solvable_. The symmetric group $S_n$ of all permutations of $n$ roots is not solvable for $n >= 5$.

#proposition(name: [Galois groups of the roots on $N$ rays])[
  For $4 <= N <= 12$, let $f$ be the minimal polynomial of the root of $x^N = x cm +1$ on the ray of $+$, or on another ray, and let $n$ be its degree. The Galois group of $f$ is the full symmetric group $S_n$. So for $5 <= N <= 12$ neither root can be written with radicals, except the root $1 slash rho$ on the other rays for $N = 5$, which has degree $3$. For the ray of $+$ the same holds for every $N$, by a theorem of Osada @osada.
] <prop-sn>

#proof[
  + We use Dedekind's theorem: if a prime $p$ does not divide the discriminant of $f$, and $f$ factors modulo $p$ into irreducible factors of degrees $d_1, dots, d_k$, then the Galois group contains a permutation of the roots with cycles of lengths $d_1, dots, d_k$ @chebotarev.
  + For each $f$ we find three such primes. At the first, $f$ stays irreducible. This gives an $n$-cycle, so the group is transitive.
  + At the second, $f$ factors with degrees $1$ and $n - 1$. This gives an $(n - 1)$-cycle fixing one root, so the group is doubly transitive, and hence primitive.
  + At the third, the degrees are a single $2$ and otherwise odd numbers. A suitable odd power of the corresponding permutation is a transposition.
  + A primitive permutation group that contains a transposition is the whole symmetric group. So the Galois group is $S_n$.
  + For nine rays the three primes are as follows; those for the other $N$ were found the same way (`notes/primes/galois_sn.py`).

#align(center, text(size: 0.9em, table(columns: 4, inset: 5pt, align: center,
  table.header([*root*], [*irreducible mod*], [*degrees $1, 8$ mod*], [*transposition from*]),
  [ray of $+$: $x^9 - x - 1$], [$2$], [$23$], [$1, 1, 2, 5$ mod $41$],
  [other rays: $x^9 + x - 1$], [$2$], [$17$], [$2, 7$ mod $13$],
)))
]

So the nine-ray root $0.824301$ is an algebraic number of degree $9$ that cannot be built from whole numbers by arithmetic and radicals, and the same is true on every ray from five rays to twelve, apart from $1 slash rho$. With four rays the group is $S_4$, which is solvable, and both roots can be written with radicals.

*Roots modulo primes.* Chebotarev's density theorem says more: each cycle type occurs for a share of the primes equal to its share of $S_n$ @chebotarev. In particular, the equation $x^N = x + 1$ has a solution modulo $p$ for a share of the primes equal to the share of permutations of $N$ things with a fixed point (counted by OEIS A002467),
$
1 - 1 / 2! + 1 / 3! - dots.c plus.minus 1 / N! quad arrow.r quad 1 - 1 / e approx 0.632.
$
For $N = 2, 3, 5, 9$ this predicts $0.5$, $0.667$, $0.633$ and $0.632$; the primes below $20 thin 000$ give $0.496$, $0.663$, $0.632$ and $0.631$.

*Even numbers of rays.* Replacing $x$ by $-x$ turns $x^N + x - 1$ into $x^N - x - 1$ when $N$ is even. So for even $N$ the root on the other rays is minus the negative real root of $x^N - x - 1$: the two magnitudes are conjugate up to sign. For $N = 2$ this is $k = -psi = 1 slash phi$; for $N = 4, 6, 8$ it gives $0.724492$, $0.778090$, $0.811652$.

== Changing the constant <sec-constant>

Otoor asked on the server what the plastic numbers can tell us about $eta$ and $mu$. The connection appears when the constant $+1$ in the golden and plastic equations is replaced by another number. Over the reals, $x^2 = x + 1$ has the two roots $phi$ and $psi$, but, as Otoor pointed out, $x^2 = x - 1$ has no real root: its discriminant is $-3$. On the tripod, $x^3 = x cm +1$ has a root on every ray (@thm-plastic), but $x^3 = x cm -1$ has none. This section explains both facts, finds the solutions for every constant, and shows what happens when more signs are available. The key is to look at a single step of combination.

Throughout, $N >= 2$ and $k >= 2$, and we work in $T_N$, the hedgehog with $N$ rays of @sec-galois; for $N = 3$ this is $T$. Powers on $T_N$ are computed as in @prop-zpow: $(sg, m)^k = (k sg, m^k)$.

=== One step of combination

#lemma(name: [One step])[
  Let $c = (sg_c, a)$ with $a > 0$, and let $x in T_N$. Then $x cm c$ is obtained from $x$ in one of three ways:
  + _outward:_ if $x = 0$ or $sg_x = sg_c$, then $x cm c = (sg_c, m_x + a)$;
  + _inward:_ if $sg_x eq.not sg_c$ and $m_x > a$, then $x cm c = (sg_x, m_x - a)$;
  + _through $0$:_ if $sg_x eq.not sg_c$ and $m_x <= a$, then $x cm c = (sg_c, a - m_x)$, read as $0$ if $m_x = a$.
  In each case $d(x, x cm c) = a$.
] <lem-one-step>

#proof[
  + The three formulas are @def-cm, sorted by the position of $x$ relative to $c$.
  + _Outward:_ $x$ and $x cm c$ lie on the ray of $c$ (or $x = 0$), with magnitudes $m_x$ and $m_x + a$, so their distance is $a$.
  + _Inward:_ both lie on the ray of $x$, with magnitudes $m_x$ and $m_x - a$, so their distance is $a$.
  + _Through $0$:_ the path from $x$ to $x cm c$ runs to $0$ and on along the ray of $c$, and its length is $m_x + (a - m_x) = a$.
]

So combining with $c$ moves every number a distance $m_c$, as in @prop-se-dist. Only the outward step moves away from $0$ along the ray of $x$, and it happens exactly when $x$ already lies on the ray of $c$. An equation $x^k = x cm c$ therefore asks for a number whose $k$-th power is one step away from it, and the three kinds of step lead to three kinds of solution. Their magnitudes are governed by the following lemma.

#lemma(name: [The three magnitude equations])[
  Let $k >= 2$ and $a > 0$.
  + The equation $r^k = r + a$ has exactly one positive solution, and it exceeds $1$.
  + The equation $m^k + m = a$ has exactly one positive solution, and it is less than $a$.
  + Let $m_* = k^(-1 slash (k - 1))$ and $a_* = m_* (1 - 1 slash k)$. The equation $m^k = m - a$ has two positive solutions if $a < a_*$, one if $a = a_*$ and none if $a > a_*$. All of them lie in $(a, 1)$. For $k = 3$, $m_* = 1 slash sqrt(3)$ and $a_* = 2 slash (3 sqrt(3)) approx 0.385$.
] <lem-magnitudes>

#proof[
  + Let $h(r) = r^k - r - a$. For $0 < r <= 1$ we have $r^k <= r$, so $h(r) < 0$. On $[1, infinity)$, $h'(r) = k r^(k - 1) - 1 > 0$, so $h$ is increasing there, and it is unbounded. Hence $h$ has exactly one positive zero, and it exceeds $1$.
  + The function $m^k + m$ increases from $0$ to $infinity$ on $(0, infinity)$, so it takes the value $a$ exactly once. At that point $m = a - m^k < a$.
  + Write the third equation as $g(m) = a$ with $g(m) = m - m^k$. A positive solution has $m - a = m^k > 0$ and $m^k < m$, so it lies in $(a, 1)$.
  + On $(0, 1)$, $g'(m) = 1 - k m^(k - 1)$ vanishes only at $m_*$. So $g$ increases from $g(0) = 0$ to $g(m_*)$ and then decreases to $g(1) = 0$.
  + Since $m_*^(k - 1) = 1 slash k$, the maximum is $g(m_*) = m_* - m_* slash k = a_*$.
  + Hence $g$ takes each value in $(0, a_*)$ exactly twice, the value $a_*$ once, and no larger value.
]

=== The solutions

#theorem(name: [The golden equation with any constant])[
  Let $c = (sg_c, a)$ with $a > 0$. The solutions of $x^k = x cm c$ in $T_N$ are:
  + _outward:_ the number $(sg_c, r)$ with $r^k = r + a$, if $(k - 1) sg_c = 0$;
  + _through $0$:_ the numbers $(s, m)$ with $m^k + m = a$, one for each sign $s eq.not sg_c$ with $k s = sg_c$;
  + _inward:_ the numbers $(s, m)$ with $m^k = m - a$, for each sign $s eq.not sg_c$ with $(k - 1) s = 0$.
  There are no others.
] <thm-any-constant>

#proof[
  + $x eq.not 0$, since $0^k = 0$ but $0 cm c = c eq.not 0$. Write $x = (s, m)$, so that $x^k = (k s, m^k)$.
  + By @lem-one-step, $x cm c$ is reached from $x$ by an outward step, an inward step or a step through $0$. We take the three in turn.
  + _Outward:_ $s = sg_c$ and $x cm c = (sg_c, m + a)$. This equals $x^k$ exactly when $k sg_c = sg_c$ and $m^k = m + a$.
  + _Inward:_ $s eq.not sg_c$, $m > a$ and $x cm c = (s, m - a)$. This equals $x^k$ exactly when $k s = s$ and $m^k = m - a$. The condition $m > a$ then holds automatically, since $m - a = m^k > 0$.
  + _Through $0$:_ $s eq.not sg_c$, $m <= a$, and $x cm c$ is $(sg_c, a - m)$, or $0$ if $m = a$. Since $x^k eq.not 0$, we need $m < a$; then $x cm c = x^k$ exactly when $k s = sg_c$ and $m^k = a - m$, and the condition $m < a$ holds automatically.
  + The conditions $k sg_c = sg_c$ and $k s = s$ are $(k - 1) sg_c = 0$ and $(k - 1) s = 0$. So the three cases give exactly the numbers listed, and every listed number satisfies the conditions of its case.
]

For a constant of magnitude $1$ the third kind cannot occur, since $a_* < m_* < 1$. It is convenient to state this case separately. A _unit_ is a number of magnitude $1$, and a _$k$-th root_ of a unit $c$ is a unit $u$ with $u^k = c$. For a unit $u$ and $m > 0$, write $m u$ for the number of magnitude $m$ on the ray of $u$. Let $r_k > 1$ and $kappa_k in (0, 1)$ be the positive roots of $r^k = r + 1$ and $kappa^k = 1 - kappa$. For $k = 2$ these are $phi$ and $1 slash phi$; for $k = 3$ they are $rho$ and $kappa$.

#corollary(name: [Unit constants])[
  Let $c$ be a unit of $T_N$. The solutions of $x^k = x cm c$ are the number $r_k c$, if $c$ is its own $k$-th root, and the numbers $kappa_k u$, one for each $k$-th root $u$ of $c$ other than $c$. In particular, the equation has a solution if and only if $c$ has a $k$-th root.
] <cor-unit-constant>

#proof[
  + With $a = 1$, the inward kind of @thm-any-constant does not occur, since $1 > a_*$ (@lem-magnitudes).
  + The outward solution $(sg_c, r_k) = r_k c$ exists when $k sg_c = sg_c$, that is, when $c^k = c$.
  + The solutions through $0$ are the numbers $kappa_k (s, 1)$ with $s eq.not sg_c$ and $k s = sg_c$, that is, $kappa_k u$ for the $k$-th roots $u eq.not c$ of $c$.
  + If $c$ is its own $k$-th root, there is a solution. Otherwise every $k$-th root of $c$ differs from $c$, so there is a solution exactly when $c$ has a $k$-th root.
]

The corollary includes @prop-gold (with $N = 3$, $k = 2$: the unit $+1$ has the single square root $+1$ on the tripod), @thm-plastic ($N = k = 3$) and @prop-n-arms ($k = N$, where every sign is an $N$-th root of $+1$). The following table lists the cases discussed on the server. On the hedgehog with four rays the signs are $+1$, $i$, $-1$, $-i$, the quarter turns, as in @fig-nine.

#align(center, text(size: 0.9em, table(columns: 4, inset: 5pt, align: (center, center, center, left),
  table.header([*rays*], [*equation*], [*roots of the constant*], [*solutions*]),
  [$2$ (real line)], [$x^2 = x cm +1$], [$+1, -1$], [$phi$ and $(1 slash phi)(-1) = psi$],
  [$2$], [$x^2 = x cm -1$], [none], [none],
  [$4$ (with $i$)], [$x^2 = x cm -1$], [$i, -i$], [$(1 slash phi) i$ and $(1 slash phi)(-i)$],
  [$3$ (tripod)], [$x^3 = x cm +1$], [$+1, -1, |1$], [$rho$, $-kappa$, $|kappa$],
  [$3$], [$x^3 = x cm -1$], [none], [none],
  [$9$ (with $eta$)], [$x^3 = x cm -1$], [$eta, -eta, |eta$], [$kappa eta$, $kappa (-eta)$, $kappa (|eta)$],
  [$9$], [$x^3 = x cm |1$], [$mu, -mu, |mu$], [$kappa mu$, $kappa (-mu)$, $kappa (|mu)$],
)))

The corollary separates the two ingredients of a root. Its _direction_ is a $k$-th root of the constant. Its _magnitude_ is $r_k$ if that direction is the constant itself, and $kappa_k$ otherwise. The magnitudes depend only on $k$: the golden pair $phi$, $1 slash phi$ for squares and the plastic pair $rho$, $kappa$ for cubes, whatever the constant and whatever the number of rays. The signs enter only through the directions, and an equation fails to have a solution exactly when its constant has no $k$-th root among the available signs.

This is the obstruction already met in @eta: on the tripod, $-1$ and $|1$ have no cube roots (@prop-roots). Adjoining $eta$ removes it, and the plastic equation with constant $-1$ then has three roots, all of magnitude $kappa$, on the rays of the three cube roots $eta$, $-eta$, $|eta$ of $-1$ (@fig-constant). In this sense $eta$ supplies the direction and $kappa$ the magnitude. Leon made this comparison on the server, pairing $kappa$ with the equation $x^3 = x - 1$. On the tripod that equation has no solution, and on nine rays its solutions are $kappa eta$, $kappa (-eta)$ and $kappa (|eta)$. The same pattern holds on the real line: $x^2 = x - 1$ has no real solution because $-1$ has no square root among the signs $plus.minus 1$, and on four rays it has the solutions $(1 slash phi) i$ and $(1 slash phi)(-i)$. In the complex plane the same equation has the roots $e^(plus.minus i pi slash 3)$, of magnitude $1$. The difference is that the four-ray hedgehog combines numbers by @def-cm, whereas the complex plane adds them as vectors.

#figure(
  {
    let K = KAP
    let KC = 1 - KAP
    nine-steps(
      circles: ((KC, 250deg, $kappa^3$), (K, 250deg, $kappa$), (1.0, 250deg, $1$)),
      paths: ((3, K, 0, KC, COL.at(0)), (6, K, 0, KC, COL.at(0)),
              (1, K, 3, KC, COL.at(1)), (4, K, 3, KC, COL.at(1)), (7, K, 3, KC, COL.at(1)),
              (2, K, 6, KC, COL.at(2)), (5, K, 6, KC, COL.at(2)), (8, K, 6, KC, COL.at(2))),
      outward: ((0, RHO, RHO + 1, COL.at(0), $1$),),
      rings: ((0, KC, COL.at(0), 3.6), (3, KC, COL.at(1), 3.6), (6, KC, COL.at(2), 3.6), (0, RHO + 1, COL.at(0), 3.6)),
      roots: ((0, RHO, COL.at(0), 3.6), (3, K, COL.at(0), 3.6), (6, K, COL.at(0), 3.6),
              (1, K, COL.at(1), 3.6), (4, K, COL.at(1), 3.6), (7, K, COL.at(1), 3.6),
              (2, K, COL.at(2), 3.6), (5, K, COL.at(2), 3.6), (8, K, COL.at(2), 3.6)),
      labels: ((0, RHO, -60deg, 13, $rho$, COL.at(0)), (0, RHO + 1, -25deg, 42, $rho^3 = rho + 1$, COL.at(0)),
               (3, K, 60deg, 13, $-kappa$, COL.at(0)), (6, K, 0deg, 15, $|kappa$, COL.at(0)),
               (1, K, -20deg, 16, $kappa eta$, COL.at(1)), (4, K, 100deg, 13, $kappa (-eta)$, COL.at(1)), (7, K, 40deg, 19, $kappa (|eta)$, COL.at(1)),
               (2, K, 20deg, 15, $kappa mu$, COL.at(2)), (5, K, 140deg, 17, $kappa (-mu)$, COL.at(2)), (8, K, -80deg, 13, $kappa (|mu)$, COL.at(2)),
               (0, KC, -65deg, 15, $+kappa^3$, COL.at(0)), (3, KC, 100deg, 13, $-kappa^3$, COL.at(1)), (6, KC, 0deg, 20, $|kappa^3$, COL.at(2))),
    )
    v(4pt)
    align(center, block(stroke: 0.5pt + luma(190), inset: 8pt, radius: 2pt, text(size: 8.5pt, grid(columns: 2, column-gutter: 24pt,
      grid(columns: 2, column-gutter: 6pt, row-gutter: 5pt, align: (center + horizon, left + horizon),
        grid.cell(colspan: 2)[*Symbols*],
        key-root(), [a solution $x$],
        key-ring(), [the value $x cm c = x^3$],
        key-arrow(), [the step from $x$ to $x cm c$, of length $1$],
        key-line(1.6pt, luma(170)), [a sign of the tripod],
        key-line(0.6pt, luma(195)), [a sign added with $eta$],
        key-line(0.5pt, luma(175), dash: "dashed"), [circles of radius $kappa^3$, $kappa$, $1$],
      ),
      grid(columns: 2, column-gutter: 6pt, row-gutter: 5pt, align: (center + horizon, left + horizon),
        grid.cell(colspan: 2)[*Colour: the constant $c$*],
        key-swatch(COL.at(0)), [$c = +1$: #h(3pt) $rho$, $-kappa$, $|kappa$],
        key-swatch(COL.at(1)), [$c = -1$: #h(3pt) $kappa eta$, $kappa (-eta)$, $kappa (|eta)$],
        key-swatch(COL.at(2)), [$c = |1$: #h(3pt) $kappa mu$, $kappa (-mu)$, $kappa (|mu)$],
        grid.cell(colspan: 2)[*Two kinds of step*],
        [outward], [$rho^3 - rho = 1$, #h(2pt) $rho approx 1.3247$],
        [through $0$], [$kappa + kappa^3 = 1$, #h(2pt) $kappa approx 0.6823$],
      ),
    ))))
  },
  caption: [All solutions of $x^3 = x cm c$ on nine rays, for the three constants $+1$, $-1$, $|1$. Every solution lies one step of length $1$ from its cube. The root $rho$ steps outward along its own ray; every other root has magnitude $kappa$ and steps through $0$, landing at $kappa^3$ on the ray of its constant. Each group sits on the rays of the three cube roots of its constant. On the tripod only the thick rays exist, so only the red group survives; the blue and green groups need $eta$ and $mu$. Every ray except that of $+1$ carries exactly one root of magnitude $kappa$.],
) <fig-constant>

*Counting solutions.* For a unit constant, the number of solutions equals the number of $k$-th roots of the constant. On the tripod this is $1$ when $3 divides.not k$, and $3$ or $0$ when $3 divides k$ (@prop-roots). In the tower of signs it is $3^v$, where $3^v$ is the largest power of $3$ dividing $k$ (@prop-tower-roots). If every rational fraction of a turn were a sign, every unit would have exactly $k$ $k$-th roots, and the equation would have exactly $k$ solutions, as many as its degree. In this one family, the count behaves like the fundamental theorem of algebra; @equations discusses how far this goes.

For constants of any magnitude the theorem gives an exact count, and a bound in terms of the number of rays.

#corollary(name: [Number of solutions])[
  On $N$ rays let $g = gcd(k, N)$ and $h = gcd(k - 1, N)$, and let $c = (sg_c, a)$ with $a > 0$. Let $e$ be the number of positive solutions of $m^k = m - a$: $2$ if $a < a_*$, $1$ if $a = a_*$, $0$ if $a > a_*$ (@lem-magnitudes).
  + If $(k - 1) sg_c = 0$, the equation $x^k = x cm c$ has exactly $1 + (g - 1) + e (h - 1)$ solutions.
  + Otherwise it has exactly $t + e h$ solutions, where $t = g$ if $g$ divides $sg_c$ and $t = 0$ if not.
  In every case there are at most $g + 2h$ solutions.
] <cor-count>

#proof[
  + The signs $s$ with $k s = sg_c$ in $ZZ_N$ form either the empty set or a coset of the $g$ solutions of $k s = 0$; they exist exactly when $g$ divides $sg_c$. The signs with $(k - 1) s = 0$ are $h$ in number.
  + The sign $sg_c$ itself solves $k s = sg_c$ exactly when $(k - 1) sg_c = 0$, and it solves $(k - 1) s = 0$ under the same condition. So both exclusions $s eq.not sg_c$ in @thm-any-constant remove one sign exactly when the outward solution exists.
  + _Case $(k - 1) sg_c = 0$._ Then $k sg_c = sg_c$, so $g$ divides $sg_c$. There is one outward solution, $g - 1$ solutions through $0$, and $e$ inward solutions on each of the $h - 1$ remaining rays.
  + _Otherwise._ There is no outward solution, $t$ solutions through $0$, and $e$ inward solutions on each of the $h$ rays.
  + In the first case the count is at most $g + 2h - 2$, and in the second at most $g + 2h$, since $e <= 2$.
]

On the tripod with $k = 3$, $g = 3$ and $h = 1$, so there are at most $5$ solutions; since $(k - 1) sg_c = 0$ only for $sg_c = 0$, there are $1 + 2 + 0 = 3$ solutions for constants on the ray of $+$, and $e <= 2$ inward ones, on the ray of $+$, for the others. On $18$ rays with $k = 3$ the bound is $g + 2h = 3 + 4 = 7$, and it is attained by a constant of sign $6$ and magnitude $0.2$: three solutions through $0$ and two inward ones on each of the rays of signs $0$ and $9$. So the bound is sharp, and it exceeds the degree.

*Other magnitudes.* Two magnitudes of the constant are worth singling out.

- _Magnitude $2$._ The equation for the step through $0$ is $m^3 + m = 2$, which factors as $(m - 1)(m^2 + m + 2) = 0$, so $m = 1$, and the roots of the second kind are units. On the tripod, $x^3 = x cm +2$ is solved by $-1$ and $|1$, besides the outward root $r approx 1.5214$ with $r^3 = r + 2$. On nine rays, $x^3 = x cm -2$ is solved by $eta$, $-eta$ and $|eta$ themselves: $eta^3 = -1$, and $eta cm -2 = -1$ because $-2$ prevails (@fig-constant-two). The real analogue is $x^2 = x + 2 = (x - 2)(x + 1)$, whose negative root is $-1$, for the same reason: $1 + 1 = 2$.
- _Small magnitudes._ By @lem-magnitudes, inward roots appear exactly when $a <= a_*$, which is $2 slash (3 sqrt(3)) approx 0.385$ for cubes. On the tripod an inward root needs $(k - 1) s = 0$; for $k = 3$ this means $2 s = 0$, so $s = 0$. Inward roots therefore lie on the ray of $+$, and the constant lies on another ray. For example, $x^3 = x cm -0.2$ has exactly two solutions, $+0.2091$ and $+0.8789$, and each steps $0.2$ towards $0$ (@fig-inward).

#figure(
  {
    let R2 = 1.5213797
    nine-steps(u: 64.0, W: 400.0, H: 285.0, cx: 135.0, cy: 150.0, plus-len: 3.85, len: 1.6,
      circles: ((1.0, 250deg, $1$),),
      paths: ((3, 1.0, 0, 1.0, COL.at(0)), (6, 1.0, 0, 1.0, COL.at(0)),
              (1, 1.0, 3, 1.0, COL.at(1)), (4, 1.0, 3, 1.0, COL.at(1)), (7, 1.0, 3, 1.0, COL.at(1)),
              (2, 1.0, 6, 1.0, COL.at(2)), (5, 1.0, 6, 1.0, COL.at(2)), (8, 1.0, 6, 1.0, COL.at(2))),
      outward: ((0, R2, R2 + 2, COL.at(0), $2$),),
      rings: ((0, 1.0, COL.at(0), 4.0), (3, 1.0, COL.at(1), 5.6), (6, 1.0, COL.at(2), 5.6), (0, R2 + 2, COL.at(0), 3.6)),
      roots: ((0, R2, COL.at(0), 3.6), (3, 1.0, COL.at(0), 3.0), (6, 1.0, COL.at(0), 3.0),
              (1, 1.0, COL.at(1), 3.6), (4, 1.0, COL.at(1), 3.6), (7, 1.0, COL.at(1), 3.6),
              (2, 1.0, COL.at(2), 3.6), (5, 1.0, COL.at(2), 3.6), (8, 1.0, COL.at(2), 3.6)),
      labels: ((0, R2, -60deg, 15, $r approx 1.5214$, COL.at(0)), (0, R2 + 2, -25deg, 40, $r^3 = r + 2$, COL.at(0)),
               (0, 1.0, -70deg, 13, $+1$, COL.at(0)),
               (3, 1.0, 75deg, 15, $-1$, COL.at(0)), (6, 1.0, 0deg, 17, $|1$, COL.at(0)),
               (1, 1.0, -20deg, 14, $eta$, COL.at(1)), (4, 1.0, 100deg, 12, $-eta$, COL.at(1)), (7, 1.0, 40deg, 15, $|eta$, COL.at(1)),
               (2, 1.0, 20deg, 14, $mu$, COL.at(2)), (5, 1.0, 140deg, 14, $-mu$, COL.at(2)), (8, 1.0, -80deg, 12, $|mu$, COL.at(2))),
    )
    v(4pt)
    align(center, block(stroke: 0.5pt + luma(190), inset: 8pt, radius: 2pt, text(size: 8.5pt,
      grid(columns: 6, column-gutter: 6pt, align: center + horizon,
        key-root(), [a solution],
        key-ring(), [a value $x cm c$],
        key-both(), [a solution of one equation and a value of another],
      ))))
  },
  caption: [The solutions of $x^3 = x cm c$ on nine rays for $c = +2$ (red), $c = -2$ (blue) and $c = |2$ (green). Every step now has length $2$. Every root of the second kind is a unit, so all eight lie on the unit circle, and each step through $0$ runs from one unit to another. The point $-1$ is a solution for $c = +2$ and the value $eta cm -2$; the point $|1$ is likewise a solution for $c = +2$ and the value $mu cm |2$.],
) <fig-constant-two>

#figure(
  {
    let W = 380.0
    let H = 250.0
    let x0 = 40.0
    let xs = 300.0
    let y0 = 150.0
    let ys = 130.0
    let X(m) = x0 + m * xs
    let Y(v) = y0 - v * ys
    let P(m, v) = (X(m) * 1pt, Y(v) * 1pt)
    let a = 0.2
    let lo = 0.2091488
    let hi = 0.8788850
    let line-y = 225.0
    box(width: W * 1pt, height: H * 1pt, {
      arrow-seg((X(0), Y(0)), (X(1.12), Y(0)), luma(150), thickness: 0.5pt, head: 5.0)
      arrow-seg((X(0), Y(-0.22)), (X(0), Y(1.0)), luma(150), thickness: 0.5pt, head: 5.0)
      place(top + left, dx: X(1.13) * 1pt, dy: Y(0) * 1pt - 5pt, text(size: 8pt)[$m$])
      for t in (0.2, 0.4, 0.6, 0.8, 1.0) {
        place(top + left, line(start: P(t, 0), end: (X(t) * 1pt, (Y(0) + 3) * 1pt), stroke: 0.5pt + luma(150)))
        place(top + left, dx: X(t) * 1pt - 8pt, dy: (Y(0) + 4) * 1pt, box(width: 16pt, align(center, text(size: 6.5pt, fill: luma(110), str(t)))))
      }
      let pts(f, m0, m1) = range(81).map(i => { let m = m0 + (m1 - m0) * i / 80; P(m, f(m)) })
      let cubic = pts(m => m * m * m, 0.0, 1.0)
      place(top + left, curve(stroke: 1.1pt + black.lighten(20%), curve.move(cubic.at(0)), ..cubic.slice(1).map(q => curve.line(q))))
      place(top + left, line(start: P(0, -a), end: P(1.08, 1.08 - a), stroke: 1.1pt + COL.at(1)))
      let t = 2 / (3 * calc.sqrt(3))
      place(top + left, line(start: P(0.17, 0.17 - t), end: P(1.08, 1.08 - t), stroke: (paint: luma(140), thickness: 0.6pt, dash: "dashed")))
      place(top + left, dx: X(0.96) * 1pt, dy: Y(0.97) * 1pt - 12pt, text(size: 8pt)[$m^3$])
      place(top + left, dx: X(1.09) * 1pt, dy: Y(0.88) * 1pt - 5pt, text(size: 8pt, fill: COL.at(1))[$m - 0.2$])
      place(top + left, dx: X(1.09) * 1pt, dy: Y(1.08 - t) * 1pt - 5pt, text(size: 8pt, fill: luma(110))[$m - 0.385$])
      let tm = 1 / calc.sqrt(3)
      place(top + left, dx: X(tm) * 1pt - 2pt, dy: Y(tm * tm * tm) * 1pt - 2pt, circle(radius: 2pt, fill: luma(120)))
      place(top + left, dx: X(tm) * 1pt + 4pt, dy: Y(tm * tm * tm) * 1pt + 2pt, text(size: 7pt, fill: luma(110))[touches at $m = 1 slash sqrt(3)$])
      for m in (lo, hi) {
        place(top + left, dx: X(m) * 1pt - 2.6pt, dy: Y(m * m * m) * 1pt - 2.6pt, circle(radius: 2.6pt, fill: COL.at(1)))
        place(top + left, line(start: P(m, m * m * m), end: (X(m) * 1pt, (line-y - 4) * 1pt), stroke: (paint: COL.at(1).lighten(40%), thickness: 0.5pt, dash: "dashed")))
      }
      place(top + left, line(start: (X(0) * 1pt, line-y * 1pt), end: (X(1.1) * 1pt, line-y * 1pt), stroke: 1.6pt + luma(170)))
      place(top + left, dx: X(1.12) * 1pt, dy: line-y * 1pt - 6pt, text(size: 9.5pt, fill: COL.at(0))[$+$])
      place(top + left, dx: X(0) * 1pt - 1.8pt, dy: line-y * 1pt - 1.8pt, circle(radius: 1.8pt, fill: black))
      place(top + left, dx: X(0) * 1pt - 3pt, dy: (line-y + 5) * 1pt, text(size: 7.5pt)[$0$])
      for (m, lab) in ((lo, "0.2091"), (hi, "0.8789")) {
        let v = m - a
        let arcpts = range(25).map(i => { let q = i / 24; ((X(m) + (X(v) - X(m)) * q) * 1pt, (line-y - 4 - 16 * calc.sin(q * 180deg)) * 1pt) })
        place(top + left, curve(stroke: 1.2pt + COL.at(1), curve.move(arcpts.at(0)), ..arcpts.slice(1, 22).map(q => curve.line(q))))
        let p21 = arcpts.at(21)
        arrow-seg((p21.at(0) / 1pt, p21.at(1) / 1pt), (X(v) + 1.0, line-y - 4.5), COL.at(1), thickness: 1.2pt, head: 5.5)
        place(top + left, dx: ((X(m) + X(v)) / 2) * 1pt - 8pt, dy: (line-y - 31) * 1pt, box(width: 16pt, align(center, text(size: 7.5pt, fill: COL.at(1))[$0.2$])))
        place(top + left, dx: X(v) * 1pt - 3.4pt, dy: line-y * 1pt - 3.4pt, circle(radius: 3.4pt, fill: white, stroke: 1.1pt + COL.at(1)))
        place(top + left, dx: X(m) * 1pt - 3.4pt, dy: line-y * 1pt - 3.4pt, circle(radius: 3.4pt, fill: COL.at(1)))
        place(top + left, dx: X(m) * 1pt - 15pt, dy: (line-y + 6) * 1pt, box(width: 30pt, align(center, text(size: 7.5pt, fill: COL.at(1), lab))))
      }
    })
  },
  caption: [Inward steps: $x^3 = x cm -0.2$ on the tripod. Above, the curve $m^3$ and the line $m - 0.2$ cross twice, at the magnitudes of the two solutions. Below, the ray of $+$ with the two solutions (filled) and their values $x cm -0.2$ (hollow): each solution steps $0.2$ towards $0$ along its own ray. The dashed line $m - 0.385$ touches the curve; for constants of larger magnitude there are no inward solutions.],
) <fig-inward>

These statements were checked numerically by a direct scan of every ray: for unit constants on hedgehogs with $3$, $5$, $7$, $9$, $15$ and $27$ rays for cubes and with four rays for squares (`notes/eta/cube_equations.py`), and for constants of magnitudes between $0.05$ and $3$ on $3$, $4$, $5$ and $9$ rays for squares and cubes (`notes/eta/any_constant.py`).

== $k$-nacci numbers <sec-nacci>

The Fibonacci recursion adds the last two terms; the $k$-nacci recursion adds the last $k$. For $k = 3$ it gives the tribonacci numbers $1, 1, 2, 4, 7, 13, 24, dots$, and the ratio of consecutive terms tends to the tribonacci constant $1.839 dots$, the positive root of $r^3 = r^2 + r + 1$. Since combination is not associative, a sum of $k$ terms needs the flat sum, and we use the recursion $x_(n + k) = flatsum(x_(n + k - 1), dots, x_n)$. Fusion by a nonzero number turns and stretches all terms alike, so it commutes with the flat sum, and the powers of $x$ satisfy the recursion exactly when
$
x^k = flatsum(x^(k - 1), dots, x, +1).
$
For $k = 2$ this is the golden equation of @prop-gold. The flat sum makes sense on a hedgehog with $N$ rays, as the top ray total minus the second.

#proposition(name: [$k$-nacci roots])[
  On the hedgehog with $N >= 2$ rays and $k >= 2$, the equation $x^k = flatsum(x^(k - 1), dots, x, +1)$ has exactly one solution on the ray of $+$, the $k$-nacci constant: the root $r in (1, 2)$ of $r^k = r^(k - 1) + dots.c + r + 1$. On the ray of a sign $sg eq.not 0$ of order $M$ in $ZZ_N$, it has a solution exactly when $M$ divides $k$, and then exactly one, with magnitude the root $m in (0, 1)$ of
  $
  m^k (2 + m + m^2 + dots.c + m^(M - 1)) = 1.
  $
] <prop-nacci>

#proof[
  + On the ray of $+$ all terms lie on one ray, and the flat sum is the ordinary sum. The equation reads $r^k = r^(k - 1) + dots.c + r + 1$, whose positive solution is the $k$-nacci constant.
  + Now let $x = (sg, m)$ with $sg$ of order $M >= 2$. The power $x^j$ lies on the ray of $j sg$.
  + So the ray totals are $T_i = sum m^j$, summed over $0 <= j <= k - 1$ with $j equiv i space (mod M)$, for $i = 0, dots, M - 1$; the total $T_i$ belongs to the ray of $i sg$. The left side $x^k$ lies on the ray of $k sg$.

  #case[Case $m > 1$][
    + Compare $T_(k - 1)$ with $T_k$, indices modulo $M$.
    + The terms $m^(k - 1), m^(k - 1 - M), dots$ of the first are larger than the terms $m^(k - M), m^(k - 2M), dots$ of the second, and there are at least as many of them. So $T_(k - 1) > T_k$.
    + Hence the ray of $k sg$ is not the top ray, the flat sum does not lie on it, and there is no solution.
  ]
  #case[Case $m = 1$][
    + The totals count the residues of $0, dots, k - 1$ modulo $M$.
    + If $M$ divides $k$, all totals are equal, and the flat sum is $0 eq.not x^k$.
    + Otherwise the class of $k$ has fewer elements than the class of $0$, so the ray of $k sg$ is not the top ray, and there is no solution.
  ]
  #case[Case $m < 1$][
    + Termwise, $T_0 = 1 + m^M + m^(2M) + dots$ exceeds every other total, so the flat sum lies on the ray of $+$. A solution therefore requires $k sg = 0$, that is, $M | k$.
    + Then $T_1$ is the second largest total, and the flat sum is $T_0 - T_1 = (1 - m)(1 + m^M + dots.c + m^(k - M)) = (1 - m)(1 - m^k) slash (1 - m^M)$.
    + Setting this equal to $m^k$ and using $(1 - m^M) slash (1 - m) = 1 + m + dots.c + m^(M - 1)$ gives $1 - m^k = m^k (1 + m + dots.c + m^(M - 1))$, which is the displayed equation.
    + Its left side increases from $0$ to $M + 1$ on $(0, 1)$, so it has exactly one solution there.
  ]
]

With two rays this recovers a classical fact: the real polynomial $x^k - x^(k - 1) - dots.c - 1$ has a negative root, in $(-1, 0)$, exactly when $k$ is even. On the tripod the other rays carry a $k$-nacci root exactly when $3$ divides $k$:

#{
  let kn(k) = { let (a, b) = (1.0, 2.0); for _ in range(60) { let c = (a + b) / 2; if calc.pow(c, k) - range(k).map(j => calc.pow(c, j)).sum() < 0 { a = c } else { b = c } }; a }
  let ko(k) = { let (a, b) = (0.0, 1.0); for _ in range(60) { let c = (a + b) / 2; if calc.pow(c, k) * (2 + c + c * c) < 1 { a = c } else { b = c } }; a }
  align(center, text(size: 0.9em, table(columns: 7, inset: 5pt, align: center,
    [$k$], [$2$], [$3$], [$4$], [$6$], [$9$], [$12$],
    [ray of $+$], ..(2, 3, 4, 6, 9, 12).map(k => [$#num(kn(k), d: 6)$]),
    [rays of $-$ and $|$], ..(2, 3, 4, 6, 9, 12).map(k => if calc.rem(k, 3) == 0 { [$#num(ko(k), d: 6)$] } else { [none] }),
  )))
}

#figure(
  {
    let kn(k) = { let (a, b) = (1.0, 2.0); for _ in range(50) { let c = (a + b) / 2; if calc.pow(c, k) - range(k).map(j => calc.pow(c, j)).sum() < 0 { a = c } else { b = c } }; a }
    let ko(k, M) = { let (a, b) = (0.0, 1.0); for _ in range(50) { let c = (a + b) / 2; if calc.pow(c, k) * (1 + range(M).map(j => calc.pow(c, j)).sum()) < 1 { a = c } else { b = c } }; a }
    let W = 330.0
    let H = 190.0
    let (x0, y0) = (34.0, 12.0)
    let X(k) = x0 + (k - 1) * (W - x0 - 8) / 17
    let Y(v) = y0 + (2.1 - v) * (H - y0 - 24) / 1.6
    box(width: W * 1pt, height: H * 1pt, {
      place(top + left, line(start: (x0 * 1pt, Y(0.5) * 1pt), end: ((W - 4) * 1pt, Y(0.5) * 1pt), stroke: 0.6pt))
      place(top + left, line(start: (x0 * 1pt, Y(0.5) * 1pt), end: (x0 * 1pt, Y(2.1) * 1pt), stroke: 0.6pt))
      for v in (0.5, 1.0, 1.5, 2.0) {
        place(top + left, line(start: (x0 * 1pt, Y(v) * 1pt), end: ((W - 4) * 1pt, Y(v) * 1pt), stroke: (paint: luma(215), thickness: 0.5pt, dash: if v == 1.0 or v == 2.0 { "dashed" } else { "solid" })))
        place(top + left, dx: (x0 - 26) * 1pt, dy: (Y(v) - 6) * 1pt, text(size: 8.5pt)[#v])
      }
      for k in range(2, 18) {
        place(top + left, dx: (X(k) - 6) * 1pt, dy: (Y(0.5) + 4) * 1pt, box(width: 12pt, align(center, text(size: 8pt)[#k])))
      }
      place(top + left, dx: ((W + x0) / 2 - 4) * 1pt, dy: (H - 10) * 1pt, text(size: 9pt)[$k$])
      for k in range(2, 18) {
        let (x, y) = (X(k), Y(kn(k)))
        place(top + left, dx: (x - 3) * 1pt, dy: (y - 3) * 1pt, circle(radius: 3pt, fill: COL.at(0)))
        if calc.rem(k, 3) == 0 {
          let y2 = Y(ko(k, 3))
          place(top + left, dx: (x - 4) * 1pt, dy: (y2 - 4) * 1pt, circle(radius: 4pt, fill: COL.at(1), stroke: 1.6pt + COL.at(2)))
        }
        if calc.rem(k, 2) == 0 {
          let y3 = Y(ko(k, 2))
          place(top + left, dx: (x - 2.6) * 1pt, dy: (y3 - 2.6) * 1pt, circle(radius: 2.2pt, fill: white, stroke: 0.9pt + black))
        }
      }
    })
  },
  caption: [Magnitudes of the $k$-nacci roots. Filled red: the ray of $+$, rising to $2$. Blue with a green rim: the rays of $-$ and $|$ on the tripod, present for $k = 3, 6, 9, dots$ and rising to $1$. Small hollow: the other ray with two rays, present for even $k$; its point is the absolute value of the negative root of the real $k$-nacci polynomial. At $k = 6$ and $12$ the two kinds of point nearly coincide. On the tripod at $k = 3$ the blue point is $kappa$, the same magnitude as for the plastic equation.],
) <fig-nacci>

The values on the ray of $+$ are the Fibonacci, tribonacci, tetranacci and hexanacci constants (OEIS A001622, A058265, A086088, A118427). The values on the other rays for $k = 6, 9, 12$ did not appear in the OEIS in December 2026.

#corollary(name: [Shared roots])[On $N$ rays, the $N$-nacci equation and the equation $x^N = x cm +1$ of @prop-n-arms have the same solution on every ray other than that of $+$.] <cor-nacci>

#proof[
  + By @prop-n-arms the solution of $x^N = x cm +1$ off the ray of $+$ has magnitude $m$ with $m^N = 1 - m$.
  + The geometric sum gives $1 + m + dots.c + m^(N - 1) = (1 - m^N) slash (1 - m)$.
  + Multiply by $m^N$ and use step 1: $m^N (1 + m + dots.c + m^(N - 1)) = m^N (1 - m^N) slash (1 - m) = (1 - m)(1 - m^N) slash (1 - m) = 1 - m^N$.
  + Add $m^N$ to both sides: $m^N (2 + m + dots.c + m^(N - 1)) = 1$.
  + This is the equation of @prop-nacci with $k = M = N$, whose solution in $(0, 1)$ is unique.
]

So on the tripod the tribonacci equation $x^3 = flatsum(x^2, x, +1)$ and the plastic equation $x^3 = x cm +1$ share the roots $-kappa$ and $|kappa$, although their roots on the ray of $+$, $1.839287$ and $rho approx 1.324718$, differ. The reason is visible in the flat sum: for $m < 1$ the term $x^2$ is the smallest of three on three rays and is cancelled entirely. The other-ray constants of Appendix B are thus also the $N$-nacci roots. These statements were checked numerically for $N = 2, 4, 5, 6, 9$ and all signs (`notes/nacci/nacci_roots.py`).

#question(name: [Padovan])[Over $RR$, the Padovan numbers can be written as $a rho^n + b alpha^n + overline(b) overline(alpha)^n$, where $alpha$ and $overline(alpha)$ are the complex roots of $x^3 = x + 1$. On the tripod the other roots are $-kappa$ and $|kappa$. Can the Padovan numbers be expressed through $rho^n$, $(-kappa)^n$ and $(|kappa)^n$ using combination and separation? Since combination is not associative, the order of combination will matter.]

// =====================================================================================================
= The flat exponential <flatexp>

By @thm-no-hom there is no exponential function turning combination into fusion. The exponential _series_ can nevertheless be summed, if the flat sum of @flat is used in place of repeated combination. This was done by Olivia Maxwell @olivia and is also treated in the archived book @book.

#definition[For $z in T$, let $E(z) = flatsum(+1, z, z^2 slash 2!, z^3 slash 3!, dots)$. Here $z^n slash n!$ denotes $z^n$ with its magnitude divided by $n!$, and the ray totals of @def-flat are the sums of the magnitudes of the terms on each ray, which converge.]

On the ray of $+$ every term is positive and $E(+r) = +e^r$. On the other rays the terms cycle through all three rays and largely cancel.

#theorem(name: [The damped wave @olivia @book])[
  Let $r >= 0$ and $theta = sqrt(3) r slash 2$. The ray totals of the series for $|r$ are
  $
  c_k (r) = 1/3 (e^r + 2 e^(-r slash 2) cos(theta - 2 pi k slash 3)), quad k = 0, 1, 2,
  $
  on the rays of $+$, $|$ and $-$ respectively. Consequently $E(|r) = 0$ exactly when $r = r_m = 2 pi (2m + 1) slash (3 sqrt(3))$ for some $m = 0, 1, 2, dots$, that is, $r approx 1.2092, 3.6276, 6.0460, dots$. Between consecutive zeros $E(|r)$ lies on a single ray, the rays occurring in the cyclic order $+, |, -, +, dots$, and its magnitude is at most $e^(-r slash 2)$.
] <thm-wave>

#proof[
  + The term $(|r)^n slash n!$ has sign $2n$ modulo $3$. So the terms with $n equiv 0, 1, 2 space (mod 3)$ lie on the rays of $+$, $|$, $-$ respectively.
  + The ray totals are therefore the three sums $sum_(n equiv k) r^n slash n!$. The standard multisection of the exponential series with the cube roots of unity gives the formula for $c_k (r)$.
  + Adding the same amount to all three totals does not change the flat sum. So the common term $e^r slash 3$ can be dropped, and the flat sum depends only on the three numbers $u_k = cos(theta - 2 pi k slash 3)$, scaled by $2 e^(-r slash 2) slash 3$.
  + The result lies on the ray with the largest $u_k$, and its magnitude is the lead of the largest over the middle one, scaled in the same way.
  + Two of the three values tie for the largest exactly when $theta$ is an odd multiple of $pi slash 3$. This gives the zeros $r_m$. Between consecutive zeros the largest value belongs to a single $k$, and as $theta$ grows it passes from $k = 0$ to $k = 1$ to $k = 2$, that is, through the rays $+$, $|$, $-$.
  + For three cosines at angles spaced by $2 pi slash 3$, the lead of the largest over the middle is at most $3 slash 2$, attained when the largest is $1$ and the other two are $-1 slash 2$.
  + So the magnitude is at most $(2 slash 3) dot (3 slash 2) dot e^(-r slash 2) = e^(-r slash 2)$.
]

#figure(
  plot((
    (r => Fk(0, r) * 1.5 * calc.exp(r / 2) - calc.exp(r) * 0.5 * calc.exp(r / 2), COL.at(0)),
    (r => Fk(1, r) * 1.5 * calc.exp(r / 2) - calc.exp(r) * 0.5 * calc.exp(r / 2), COL.at(2)),
    (r => Fk(2, r) * 1.5 * calc.exp(r / 2) - calc.exp(r) * 0.5 * calc.exp(r / 2), COL.at(1)),
  ), 0, 8, -1.2, 1.2, w: 360, h: 130),
  caption: [The three ray totals of $E(|r)$, after removing the common part $e^r slash 3$ and rescaling by $3 e^(r slash 2) slash 2$: the curves $cos(theta - 2 pi k slash 3)$ for the rays of $+$ (red), $|$ (green) and $-$ (blue). The flat sum is the lead of the top curve over the middle one, and it vanishes where the top two cross.],
)

Off the ray of $+$, the magnitude of $E(z)$ never exceeds $e^(-2 pi slash (3 sqrt(3))) approx 0.298436$, attained at $r = 4 pi slash (3 sqrt(3))$ on the ray of $|$ (computed; this is the bound of @thm-wave at $theta = 2 pi slash 3$). In particular $E$ never takes the values $-1$ or $|1$, and it has no inverse on the whole tripod. This does not contradict @thm-no-hom, because $E(x cm y) eq.not E(x) fu E(y)$ in general. In the planar system, $E$ is the planar exponential followed by a projection onto the tripod (`planar.typ`).

#remark(name: [the limit definition])[On the real line, $e^x$ is also the limit of $(1 + x slash n)^n$, and the limit agrees with the series. Bivec2860 took this limit on the tripod, with combination for the sum and fusion for the power. Each factor $+1 cm z slash n$ involves a single combination, and the power is a fusion power, so no question of brackets arises. For $z = (sg, r)$ and $n > r$ the factor is $+(1 + r slash n)$ if $sg = +$ and $+(1 - r slash n)$ otherwise, so in the hedgehog metric the limit is $+e^r$ on the ray of $+$ and $+e^(-r)$ on the other two rays. As @thm-no-hom requires, this map does not turn combination into fusion: it sends $-1 cm |1 = 0$ to $+1$, but the images of $-1$ and $|1$ fuse to $+e^(-2)$. Unlike on the real line, the limit and the series define different functions on the tripod. At the first zero $r_0 approx 1.2092$ of @thm-wave the series gives $E(|r_0) = 0$, while the limit gives $+e^(-r_0) approx +0.298$.]

// =====================================================================================================
= Sign tables <tables>

== Tables and their arithmetic

Every binary operation on triaxial numbers that is computed sign by sign has a _sign table_: the function from pairs of signs to signs that gives the sign of the result. Fusion, diffusion and powers are examples. Such a table is a $3 times 3$ array with entries in $ZZ_3$; as elsewhere, the column gives the sign of $a$ and the row the sign of $b$. Leon observed that tables can themselves be added, entry by entry, and that sums of the basic tables have meanings @leontables. The reason is simple: adding two tables entrywise is the same as fusing the results of the two operations, because fusion adds signs. We write
$
F = a + b, quad D = a - b, quad P = a b
$
for the table of fusion, the table of diffusion, and the _power table_, which gives the sign of $a^n$ for $n = b$. The table whose every entry is $c$ is written $c$, and $k X$ means $X + dots.c + X$ ($k$ terms). Applying the mirror to every entry of a table multiplies it by $2 = -1$; we call the result the _mirror image_ of the table.

Functions from $ZZ_3 times ZZ_3$ to $ZZ_3$ form a ring under entrywise addition and multiplication. Every such function is a polynomial in $a$ and $b$ with coefficients in the field $FF_3 = ZZ_3$, so there are $3^9 = 19683$ sign tables, all of them polynomials. #lean("table_same_poly") For instance the table "are the signs equal?" is $1 - (a - b)^2$. The identities below are identities between such polynomials, but each has a meaning for the operations involved.

== Table equations

#align(center, block(width: 100%, breakable: false)[
#teq((ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$=$], (ntab((a, b) => 2 * (a + b)), [$2F$: sign of $(a fu b)^2$]))
#v(0.3em)
#teq((ntab((a, b) => 2 * (a + b)), [$2F$]), [$=$], (ntab((a, b) => 2 * a), [$F + D = 2a$]), [$+$], (ntab((a, b) => 2 * b), [$F - D = 2b$]))
])

The table $2F$ is the sign of $(a fu b)^2 = a^2 fu b^2$. It splits as $F + D$, the sign of $(a fu b) fu (a fi b) = a^2$, which depends only on the column, plus $F - D$, the sign of $b^2$, which depends only on the row. Since squaring exchanges $-$ and $|$, the table $2F$ is the mirror image of $F$: the sign of $(a fu b)^2$ is the sign of $overline(a fu b)$. #lean("table_add", "table_sub")

#align(center, block(width: 100%, breakable: false)[
#teq((ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a + b), [$F$]), [$=$], (ntab((a, b) => 0), [$3F = 0$]))
#v(0.3em)
#teq((ntab((a, b) => a - b), [$D$]), [$+$], (ntab((a, b) => b - a), [$D^T$]), [$=$], (ntab((a, b) => 0), [$0$]))
#v(0.3em)
#teq((ntab((a, b) => a + b), [$F$]), [$+$], (ntab((a, b) => a * b), [$P$]), [$+$], (ntab((a, b) => 1), [$1$]), [$=$], (ntab((a, b) => (a + 1) * (b + 1)), [$P$ shifted]))
])

The table $3F$ is the sign of a cube, which is always $+$. The transpose $D^T$ exchanges the roles of $a$ and $b$, and $D + D^T = 0$ says that $a fi b$ and $b fi a$ are inverse. The last identity is $(a + b) + a b + 1 = (a + 1)(b + 1)$: the power table shifted by one sign in each argument. #lean("table_fu_pow", "table_transpose")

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

With nine signs the power table has $81$ entries. Three copies of it send every entry to an original ray, since cubes of numbers with nine signs lie on the original rays, #lean("cube_on_axes") and nine copies make every entry $+$. Similarly, three copies of the nine-sign fusion table give the $3 times 3$ fusion table repeated in a $3 times 3$ pattern: multiplication by $3$ maps $ZZ_9$ onto the copy of $ZZ_3$ inside it.

#align(center, grid(columns: 2, column-gutter: 2em, align: bottom,
  labelled[$F$ with nine signs][#text(size: 6pt, table(columns: (11pt,) * 9, rows: 11pt, inset: 0pt, align: center + horizon, stroke: 0.3pt + luma(200),
    ..range(9).map(b => range(9).map(a => table.cell(fill: ninecol(mod9(a + b)).lighten(55%))[])).flatten()))],
  labelled[$3F$: the $3 times 3$ table, tiled][#text(size: 6pt, table(columns: (11pt,) * 9, rows: 11pt, inset: 0pt, align: center + horizon, stroke: 0.3pt + luma(200),
    ..range(9).map(b => range(9).map(a => table.cell(fill: tint.at(mod3(a + b)))[#signs.at(mod3(a + b))])).flatten()))],
))

== Fibonacci and Pascal

Since tables can be added, they can follow the Fibonacci recursion. Starting from $X_0 = D$ and $X_1 = F$ with $X_(n + 2) = X_(n + 1) + X_n$, the sequence has period $8$, and $X_4$ is the mirror image of $X_0$:

#{
  let fm = (1, 0, 1, 1, 2, 0, 2, 2, 1, 0)   // Fibonacci mod 3 from F_(-1)
  align(center, grid(columns: 9, column-gutter: 0.4em,
    ..range(9).map(n => labelled[$X_#n$][#grid3((a, b) => fm.at(n) * (a - b) + fm.at(n + 1) * (a + b), cs: 13pt)])))
}

The tables $X_2 = F + D$ and $X_7 = F - D$ are the two parts of $2F$ above. For any two starting tables, four steps multiply every entry by $2$, which is to say that they produce the mirror image. #lean("tstep", "fib_tables_mirror") With nine signs, the mirror image appears after twelve steps and the period is twenty-four. #lean("fib_tables_mirror_nine") These are the periods of the Fibonacci numbers modulo $3$ and modulo $9$: since the $n$-th table is $F_(n - 1) X_0 + F_n X_1$, the sequence of tables repeats exactly when the Fibonacci numbers do. More generally, with $3^k$ signs the period is $8 dot 3^(k - 1)$, the period of the Fibonacci numbers modulo $3^k$ @wall.

A Pascal triangle built by fusion, with $a$ at the apex, $+1$ along both edges, and each entry the fusion of the two above it, has $a^(binom(n, k))$ in row $n$ and place $k$. #lean("fpas", "fpas_eq_zpow") For $a = -2$ the signs form Pascal's triangle modulo $3$, a three-coloured Sierpiński triangle.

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
  caption: [Pascal's triangle by fusion from $-2$, with $27$ rows ($+$ pale, $-$ blue, $|$ green). The middle copy in the bottom third is the mirror image of the top third, because it is multiplied by $binom(2, 1) = 2$.],
)

== Where brackets matter, sign by sign

For numbers of magnitude $1$, the middle-weight criterion becomes a statement about signs alone. Combining three such numbers both ways round, the brackets matter for exactly $6$ of the $27$ choices of signs: those in which the three signs are different. #lean("unit_assoc_iff", "unit_same", "unit_diff", "two_one")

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

The fusion table is a Latin square: for all $a$ and $c$ the equation $a fu x = c$ has exactly one solution, as it must be for a group operation.

== Many signs

With $N$ signs the power table has the entry $n a mod N$ in row $n$ and column $a$. Drawing each sign as a colour that goes once round the colour wheel as the sign goes once round $ZZ_N$ (red for $+$, then green, then blue) gives the following pictures for $N = 3, 9, 27, 81, 243$. They were drawn with `tools/sign_tables.py`; the animation `figures/tables/power-tower.gif` runs through every $N$ from $3$ to $243$.

#let tfig(name, w: 100%) = image("figures/tables/" + name, width: w, scaling: "pixelated")
#align(center, grid(columns: 5, column-gutter: 0.4em,
  ..((3, [$3$]), (9, [$9$]), (27, [$27$]), (81, [$81$]), (243, [$243$])).map(((n, lab)) =>
    labelled(lab, tfig("power-" + str(n) + ".png", w: 72pt)))))

Each visible feature has a simple explanation.

- Row $0$ and column $0$ are entirely $+$, and row $n$ goes $n$ times round the colour wheel.
- Row $N - n$ is the mirror image of row $n$, since $-n a$ is the mirror of $n a$ (with $N$ signs the mirror is $sg |-> -sg$). Together with the symmetry $n a = a n$ this gives the picture a four-fold symmetry.
- Near $n = N slash 2$, neighbouring entries differ by almost half a turn, which produces a checkerboard. Half a turn is never a sign when $N$ is a power of $3$ (@sec-prufer), so the checkerboard drifts slowly and forms rings.
- The rings are level sets of $n a$ modulo $N$, that is, families of hyperbolas $n a = c + j N$.
- Rows divisible by $3$ use only a third of the colours; at $N = 81$, rows $27$ and $54$ use only the three original signs. Every row not divisible by $3$ uses each colour exactly once.

Adding the power table to itself $k$ times replaces row $n$ by row $k n$, so the picture becomes a $k times k$ grid of near-copies. For $k = 3$ and $N = 81$ the copies are exact: $3 n a$ modulo $81$ is determined by $n a$ modulo $27$, so $3P$ with $81$ signs is the $27$-sign table, tiled (@fig-tiling).

#figure(tfig("tiling.png", w: 100%), caption: [Three copies of the $81$-sign power table are the $27$-sign table, tiled (`figures/tables/tiling.typ`).]) <fig-tiling>

#align(center, grid(columns: 4, column-gutter: 0.5em,
  labelled([$P$, $81$ signs], tfig("power-81.png", w: 80pt)),
  labelled([$2 P$], tfig("power-81-times-2.png", w: 80pt)),
  labelled([$3 P$: exact copies], tfig("power-81-times-3.png", w: 80pt)),
  labelled([$4 P$], tfig("power-81-times-4.png", w: 80pt)),
))

Dividing the exponent instead takes roots. For $3 divides.not n$, every sign has exactly one $n$-th root, with sign $n^(-1) a$, where $n n^(-1) equiv 1$ modulo $81$. The root table is therefore the power table with its rows permuted by $n |-> n^(-1)$. Multiplying the exponent keeps neighbouring rows together; inverting it separates them, and the rings disappear.

#align(center, grid(columns: 2, column-gutter: 1em,
  labelled([powers $a^n$: the $54$ rows with $3 divides.not n$], tfig("powers-81-units.png", w: 140pt)),
  labelled([roots $a^(1 slash n)$: the same rows], tfig("roots-81.png", w: 140pt)),
))

// =====================================================================================================
// =====================================================================================================
= Equations over $T$: what is known <equations>

Many of the questions raised on the server are questions about equations: which have solutions, how many, and where. This section collects the answers found in this paper, and lists what is not known. It is meant as a map for further work.

== The structure in brief

#align(center, text(size: 0.9em, table(columns: 3, inset: 5pt, align: (left, left, center), stroke: 0.5pt + luma(180),
  table.header([*object*], [*what is known*], [*where*]),
  [$(T, cm)$], [commutative, identity $0$, two opposites for each $x eq.not 0$; not associative, and no continuous associative addition on three rays exists], [@prop-basic, @thm-mirabelle],
  [brackets], [agree on two rays; on three rays exactly when the middle term outweighs the others], [@lem-two-rays, @thm-middle],
  [$(T, fu)$], [a group with a zero adjoined, $T^times tilde.equiv ZZ_3 times RR$], [@prop-fu-structure],
  [both], [fusion distributes over combination; the only symmetries are the identity and the mirror], [@thm-distrib, @prop-aut],
  [geometry], [the hedgehog metric, in which combination is twice the midpoint], [@prop-mid, @prop-vectors],
  [maps], [no exponential function; the continuous power maps are the exponent pairs], [@thm-no-hom, @thm-no-size-sign],
  [signs], [the tower $ZZ(3^infinity)$ removes every obstruction to roots; its symmetries are named by primes], [@prop-tower-roots, @sec-primes],
)))

== Equations that are solved

#align(center, text(size: 0.9em, table(columns: 3, inset: 5pt, align: (left, left, center), stroke: 0.5pt + luma(180),
  table.header([*equation*], [*solutions*], [*where*]),
  [$b cm x = a$], [one or two; two exactly in the cases of @thm-se, and then they are the two opposites of one number], [@thm-se, @prop-se-rules],
  [$b fu x = a$], [exactly one if $b eq.not 0$], [@thm-fi],
  [$x^n = c$], [on the tripod $1$ if $3 divides.not n$, otherwise $3$ or $0$; in the tower $3^v$, where $3^v$ is the power of $3$ in $n$], [@prop-roots, @prop-tower-roots],
  [$x^k = x cm c$], [outward, through $0$ and inward solutions, for every constant and every number of rays], [@thm-any-constant],
  [$x^k = flatsum(x^(k - 1), dots, x, +1)$], [the $k$-nacci constant, and one root on each ray whose sign has order dividing $k$], [@prop-nacci],
  [$flatsum(b_1, dots, b_n, x) = a$], [at most three points, or intervals in a boundary case], [@thm-flat-se],
  [$E(|r) = 0$], [$r = 2 pi (2m + 1) slash (3 sqrt(3))$], [@thm-wave],
)))

Three features are common to all of these. First, each solution splits into a _sign condition_, a congruence for the sign in $ZZ_N$, and a _magnitude condition_, an equation for a positive real number. Second, the sign conditions are where primes enter: they are linear congruences, and they can fail only through a prime factor shared by the exponent and the number of signs. Third, the magnitude conditions are real polynomial equations, one for each way in which the terms can be arranged on the rays, as in the outward, inward and through-$0$ steps of @lem-one-step.

For equations given by a flat sum, the first two features hold in general.

#proposition(name: [Sign conditions are congruences])[
  Let $p(x) = flatsum(a_0, a_1 x, dots, a_n x^n)$ on $N$ rays, let $sg_i$ be the sign of each nonzero $a_i$, and let $c in T_N$. For a sign $s$, the _pattern_ of $s$ consists of the pairs $i < j$ of nonzero terms with $(j - i) s = sg_i - sg_j$ and, if $c = (sg_c, alpha) eq.not 0$, the indices $i$ with $i s = sg_c - sg_i$. If two signs $s$ and $s'$ have the same pattern, the solutions of $p(x) = c$ on the rays of $s$ and of $s'$ have the same magnitudes.
] <prop-sign-congruences>

#proof[
  + On the ray of $s$, write $x = (s, m)$. The term $a_i x^i$ lies on the ray of $sg_i + i s$ and has magnitude $m_(a_i) m^i$ (@prop-flat-zeros).
  + Two nonzero terms $i < j$ lie on the same ray exactly when $sg_i + i s = sg_j + j s$, that is, $(j - i) s = sg_i - sg_j$. A term $i$ lies on the ray of $c$ exactly when $i s = sg_c - sg_i$.
  + So the pattern of $s$ determines how the terms are grouped into ray totals $T_1 (m), dots, T_r (m)$, and which of them, if any, lies on the ray of $c$.
  + $p(x) = c$ means that the total on the ray of $sg_c$ is the largest and exceeds every other by at least $alpha$, with equality for the second largest; for $c = 0$ it means that the largest total is attained at least twice (@def-flat). These conditions depend only on the totals and on which of them lies on the ray of $c$, not on the names of the other rays.
  + Hence the same values of $m$ solve the equation on the rays of $s$ and of $s'$.
]

A congruence $d s = e$ in $ZZ_N$ has solutions exactly when $gcd(d, N)$ divides $e$, and then it has $gcd(d, N)$ of them. So the rays on which a flat equation can have solutions are cut out by congruences whose solvability depends only on the common factors of $N$ with the exponents $i$ and with their differences $j - i$. For a prime number of rays every nonzero $d < N$ is a unit, and every congruence has exactly one solution. The remaining question, which patterns admit solutions, concerns the magnitudes alone.

== What makes equations hard

+ _Brackets._ An expression such as $a_0 cm a_1 x cm a_2 x^2$ has no meaning until brackets are chosen, and different bracketings are different functions (@thm-middle). The flat sum is one canonical choice, used for the $k$-nacci equations, but there is as yet no general theory of polynomials built from it.
+ _No cancellation._ Combining both sides of an equation with the same number can create or destroy solutions (@se-rules). Equations are solved by separation instead, which can branch into two cases at each step.
+ _No relation between roots and coefficients._ The roots $rho$, $-kappa$, $|kappa$ of $x^3 = x cm +1$ satisfy no analogue of Vieta's formulas; for instance $kappa eq.not 1 slash rho$ (@thm-plastic).
+ _The number of solutions is not the degree._ For unit constants, $x^k = x cm c$ has as many solutions as $c$ has $k$-th roots, which equals $k$ if every rational fraction of a turn is a sign (@sec-constant). For small constants this fails: on $N$ rays there can be up to $gcd(k, N) + 2 gcd(k - 1, N)$ solutions (@cor-count). With $18$ rays, for instance, $x^3 = x cm c$ with $c$ of sign $6$ (a third of a turn) and magnitude $0.2$ has seven solutions, three through $0$ and four inward ones, two on each of the rays of $+$ and of half a turn. This was also checked by a direct scan (`notes/eta/any_constant.py`).

== Zeros of flat polynomials

A _flat polynomial_ of degree $n$ is a map $p(x) = flatsum(a_0, a_1 x, dots, a_n x^n)$ with $a_n eq.not 0$. It needs no choice of brackets, and the $k$-nacci equations of @prop-nacci are of this form. Its zeros can be counted ray by ray.

#proposition(name: [Zeros of a flat polynomial])[
  A flat polynomial of degree $n >= 1$ on the tripod has at most $2n - 1$ zeros on each ray, and so at most $6n - 3$ nonzero zeros. Its zeros are isolated.
] <prop-flat-zeros>

#proof[
  + Fix a ray, of sign $s$, and let $x = (s, m)$. The term $a_i x^i$ lies on the ray of $sg_(a_i) + i s$ and has magnitude $m_(a_i) m^i$.
  + So the ray totals are polynomials $T_0 (m)$, $T_1 (m)$, $T_2 (m)$ with nonnegative coefficients, and each power $m^i$ appears in at most one of them.
  + $p(x) = 0$ exactly when the two largest totals are equal. So every zero is a positive root of a difference $T_r - T_q$ for some pair $r eq.not q$.
  + If both $T_r$ and $T_q$ are nonzero, the coefficients of $T_r - T_q$ are positive on the powers of $T_r$ and negative on those of $T_q$. By Descartes' rule of signs @descartes, its number of positive roots is at most the number of sign changes, which is less than the number of powers involved. If only one of them is nonzero, $T_r - T_q$ has constant sign and no positive root.
  + If both are zero, they are not the two largest totals, since some term is nonzero. So they contribute no zero.
  + Let $k_0$, $k_1$, $k_2$ be the numbers of powers in the three totals, so $k_0 + k_1 + k_2 <= n + 1$. If all three are positive, the three pairs give at most $(k_0 + k_1 - 1) + (k_1 + k_2 - 1) + (k_0 + k_2 - 1) <= 2n - 1$ zeros. If only two are positive, they give at most $n$, and if only one, none. In every case there are at most $2n - 1$ zeros on the ray.
  + The zeros are roots of nonzero polynomials, so they are isolated. There are three rays.
]

The bound $6n - 3$ is far from the truth. For degree $1$ the answer is exactly $2$: the zeros of $flatsum(a_0, a_1 x)$ are the two numbers $x$ with $a_1 x$ opposite to $a_0$. For degree $2$ the following proposition gives the exact answer, $4$.

#proposition(name: [Zeros in degree two])[
  A flat polynomial of degree $2$ on the tripod has at most $4$ nonzero zeros, and $4$ is attained.
] <prop-flat-two>

#proof[
  Write $p(x) = flatsum(a_0, a_1 x, a_2 x^2)$, and $sg_i$, $c_i$ for the sign and magnitude of $a_i$. As in @prop-flat-zeros, on the ray of $s$ the term $a_i x^i$ lies on the ray of $sg_i + i s$ with magnitude $c_i m^i$.
  + Two nonzero terms $a_i x^i$ and $a_j x^j$ with $i < j$ lie on the same ray exactly when $(j - i) s = sg_i - sg_j$. Since $j - i$ is $1$ or $2$, a unit modulo $3$, this holds for exactly one of the three rays $s$.
  + _At most two nonzero terms._ If $a_0 = 0$ or $a_1 = 0$, at most two terms remain. With one term there is no nonzero zero, since one total is positive and the other two are $0$. With two terms, on the ray where they coincide there is no zero, since one total is positive and the other two are $0$. On each of the two other rays the zero is the single $m$ at which the two magnitudes agree. So there are $2$ zeros.
  + _Three nonzero terms._ By step 1 each of the three pairs of terms coincides on exactly one ray. If two pairs coincide on the same ray, all three terms lie on one ray there. So either all three coincidences happen on one ray (case A), or they happen on three different rays, one on each (case B).
  + On a ray where all three terms lie on one ray, there is no zero, as in step 2.
  + On a ray where the three terms lie on three different rays, write $m = e^t$. The logarithms of the totals are the lines $ln c_0$, $ln c_1 + t$ and $ln c_2 + 2t$, with slopes $0 < 1 < 2$. A zero is a point where the largest is attained twice. As $t$ increases, the line on top can only pass to a line of larger slope, so it changes at most twice, and the largest is attained twice only where it changes. So there are at most $2$ zeros.
  + On a ray where exactly the terms $i$ and $j$ coincide and the term $k$ is alone, the third total is $0$, and the zeros are the positive roots of $c_i m^i + c_j m^j - c_k m^k$. By Descartes' rule of signs there are at most $2$ if $k = 1$ lies between $i = 0$ and $j = 2$, and at most $1$ otherwise.
  + Case A gives at most $0 + 2 + 2 = 4$ zeros, by steps 4 and 5. Case B gives at most $2 + 1 + 1 = 4$, by step 6, since the pair $\{0, 2\}$ coincides on one ray and the pairs $\{0, 1\}$ and $\{1, 2\}$ on the two others.
  + The second polynomial of the table below has $4$ zeros.
]

For higher degrees there is no proof, but a computer search finds the same pattern. With random coefficients improved by small changes, it finds flat polynomials with exactly $2n$ nonzero zeros for every degree $n <= 7$, and none with more. The following polynomials attain $2n$; the counts were confirmed in $60$-digit arithmetic (`notes/flat/flat_separation.py`).

#{
  set text(size: 0.8em)
  align(center, table(
    columns: (auto, auto, auto), align: (center, center, left), inset: (x: 5pt, y: 4pt),
    [*degree*], [*zeros*], [*polynomial*],
    [$1$], [$2$], [$flatsum(+1, +x)$],
    [$2$], [$4$], [$flatsum(|0.003213, |0.3722 x, +5.693 x^2)$],
    [$3$], [$6$], [$flatsum(-0.0002839, -0.3109 x, -182.4 x^2, -5.918 dot 10^(-5) x^3)$],
    [$4$], [$8$], [$flatsum(-0.394, -1605 x, -3349 x^2, -817.5 x^3, +1.369 x^4)$],
    [$5$], [$10$], [$flatsum(+0.000176, |0.2092 x, +10.02 x^2, +3.719 x^3, +0.1998 x^4, |0.001025 x^5)$],
    [$6$], [$12$], [$flatsum(|6.521 dot 10^(-6), -0.01978 x, -2.325 x^2, |8.656 x^3, -0.3997 x^4, +0.01205 x^5, -1.423 dot 10^(-5) x^6)$],
    [$7$], [$14$], [$flatsum(+0.0001642, -0.3907 x, |122.6 x^2, +462.5 x^3, -580.8 x^4, -98.32 x^5, +0.4017 x^6, |8.284 dot 10^(-6) x^7)$],
  ))
}

#remark(name: [a ray-by-ray proof fails])[
  On the ray of $s$, list the nonzero terms in order of degree and record the ray on which each lies. From one term to the next the ray changes by $sg_(i+1) - sg_i + s$, which is $0$ for exactly one of the three values of $s$. So, when all coefficients are nonzero, the number of changes of ray, summed over the three rays, is exactly $2n$; with some coefficients zero it is at most $2n$. The bound $2n$ would follow if no ray carried more zeros than changes, and when the terms of a ray lie on only two rays this is Descartes' rule of signs. But it fails in general. The polynomial
  $ flatsum(+3.7247, +238.7987 x, |76.5197 x^2, |104.4999 x^3, -68.7005 x^4, +21.2865 x^5, -0.4517 x^6, |0.0003 x^7) $
  has on the ray of $+$ the sequence of rays $+, +, |, |, -, +, -, |$ with $5$ changes, but $6$ zeros, at $m approx 1.492$, $1.937$, $2.099$, $3.002$, $43.64$ and $1505.8$. In total it has $13 <= 14$ zeros, so the surplus on one ray is paid for on the others, and a proof of the bound $2n$ must count all three rays together.
]

== Open problems

+ Find a class of polynomial functions on $T$ whose definition does not depend on a choice of brackets, for example _flat polynomials_ $x |-> flatsum(a_0, a_1 x, dots, a_n x^n)$, and describe their zero sets. Is every flat polynomial equation solvable once enough signs are adjoined, and which groups of signs are enough?
+ Is $2n$ the largest number of nonzero zeros of a flat polynomial of degree $n$ on the tripod, and $(N - 1) n$ on $N$ rays (@conj-flat-zeros)? What is the answer on $N$ rays, and does the count with all rational fractions of a turn have a meaning, as it does for unit constants in @sec-constant?
+ The sign conditions in every solved case are linear congruences governed by primes. Is this always so, and does the prime $3$ (or, on $N$ rays, the primes dividing $N$) control solvability in general, as it does for roots?
+ @thm-flat-se inverts the flat sum in one unknown. Describe the solutions of $flatsum(b_1, dots, b_n, x, y) = a$ in two unknowns, and of systems of such equations.

= Conjectures about $T$ <conjectures>

This section collects statements that the computations support but that are not proved, and conjectures from elsewhere in mathematics that bear on $T$. Each conjecture is followed by its evidence.

== Zeros of flat polynomials

On $N$ rays, list the nonzero terms of a flat polynomial in order of degree and record the ray of each term on the ray of $s$. From one term to the next the ray changes by $sg_(i + 1) - sg_i + s$, which is $0$ for exactly one of the $N$ signs $s$. So the changes of ray, summed over all $N$ rays, number $(N - 1) n$ when all coefficients are nonzero, and at most $(N - 1) n$ otherwise (remark after @prop-flat-two). This suggests the following bound.

#conjecture(name: [Zeros of flat polynomials])[
  A flat polynomial of degree $n >= 1$ on $N >= 2$ rays has at most $(N - 1) n$ nonzero zeros, and this number is attained.
] <conj-flat-zeros>

The evidence is as follows.
+ _Two rays._ On the real line the flat sum is ordinary addition, and the conjecture is the statement that a real polynomial of degree $n$ has at most $n$ nonzero real roots, attained by $(x - 1)(x - 2) dots (x - n)$.
+ _Degree $1$._ The zeros of $flatsum(a_0, a_1 x)$ are the numbers $x$ with $a_1 x$ of the magnitude of $a_0$ on another ray: exactly one on each of the $N - 1$ rays $s$ on which $a_1 x$ does not lie on the ray of $a_0$.
+ _The tripod._ The conjecture holds for $n = 2$ (@prop-flat-two), and $2n$ zeros are attained for every $n <= 7$.
+ _More rays._ A search with random, locally improved coefficients attains exactly $(N - 1) n$ for $N = 4$ and $n <= 3$, for $N = 5$ and $n = 2, 3$, and for $N = 6$ and $n = 2$, and never exceeds it; the examples are confirmed in $60$-digit arithmetic (`notes/flat/flat_separation.py`).
+ _What a proof needs._ The count of changes of ray cannot be applied ray by ray (remark after @prop-flat-two), so a proof must compare the rays with each other.

== Equations and primes

@prop-sign-congruences shows that, for equations given by a flat sum, the rays that can carry solutions are cut out by congruences, and @cor-count gives the exact number of solutions in one family. What remains open is the part played by the magnitudes.

#question(name: [Solvable patterns])[Which patterns of @prop-sign-congruences admit solutions of $p(x) = c$, and is the number of solutions on a ray bounded by the number of changes of ray in its pattern plus a constant depending only on $n$?]

== Conjectures from elsewhere

The following conjectures and theorems from other parts of mathematics touch $T$ through the tower of signs, whose signs on level $n$ form $ZZ_(3^n)$, or through its constants. The status is as of December 2026. The OpenAI release of October 2026 @openaimath consists of 722 machine-produced manuscripts, most of them not yet reviewed; where it is cited below, its claims are unverified unless a formal proof is mentioned.

#{
  set text(size: 0.85em)
  table(
    columns: (1.25fr, 1.25fr, 1fr), align: (left, left, left), inset: 4.5pt,
    [*statement*], [*connection with $T$*], [*status*],
    [Kakeya sets in $(ZZ slash N ZZ)^d$ and $ZZ_p^d$ have full size, resp. dimension], [the signs of level $n$ are $ZZ_(3^n)$; the deltoid of @fig-tower-729], [proved @arsovski @dhar],
    [Kakeya sets in $RR^3$ have dimension $3$], [@fig-tower-729, Kakeya's needle], [proof announced @wangzahl, under study],
    [Artin: $2$ is a primitive root modulo infinitely many primes], [the symmetry named by $2$ (@sec-primes); that $2$ generates the units modulo every $3^n$ is proved], [open; true under GRH @hooley; one of $2, 3, 5$ works @heathbrown; a proof is claimed in @openaimath],
    [Weber's problem for $3$: the real layers of the cyclotomic $ZZ_3$-tower have class number $1$], [the tower of signs is the tower of fields $QQ(zeta_(3^n))$ (@sec-galois)], [open @washington],
    [Lehmer's problem on Mahler measures], [the plastic number $rho$ is the smallest Pisot number], [open],
    [Kushnirenko's conjecture on real roots of sparse polynomials], [the analogue of @conj-flat-zeros for sums of few monomials], [false @haas],
  )
}

The cubic residue symbol gives a further connection, developed separately. For a prime $pi$ of the Eisenstein integers of norm $p equiv 1$ modulo $3$, the symbol $(a slash pi)_3$ is one of the three cube roots of unity and is multiplicative in $a$. It therefore attaches to every integer prime to $pi$ one of three signs, and these signs fuse: a rule of signs with three signs for every such prime, with cubic reciprocity relating the rules of different primes.

// =====================================================================================================
#part("III", [Other magnitudes], [Dyadic and surreal magnitudes, and three-player games.])

= Halves and thirds <surreal>

A triaxial number consists of a sign and a magnitude, and the two can be varied independently. Part II enlarged the group of signs. This part considers enlarging the magnitudes, following a suggestion of Leon's. The motivation is a numerical coincidence: the tower of signs of @sec-prufer consists of the turns $k slash 3^n$, the dyadic rationals $k slash 2^n$ have the same shape with $2$ in place of $3$, and the dyadic rationals are where Conway's surreal numbers begin. We explain why the two constructions are nonetheless different, describe the tripod with surreal magnitudes, and compare it with three-player games.

== Two different twos

The real line has a tower of signs of its own. Its two signs are half a turn apart; adjoining $i$ adds the quarter turns, adjoining $sqrt(i)$ the eighths, and so on. The union is the group of turns $k slash 2^n$, the Prüfer $2$-group, just as the union of the triaxial tower of signs is the group of turns $k slash 3^n$. On the side of the signs, the correspondence is exact.

The dyadic rationals also appear as magnitudes, in Conway's construction of the surreal numbers @onag @knuth. The surreal numbers are created in stages, called days: $0$ on day $0$; $plus.minus 1$ on day $1$; $plus.minus 2$ and $plus.minus 1 slash 2$ on day $2$; and in general each new number is the simplest number between two existing neighbours, which on finite days is their midpoint. The numbers created on finite days are exactly the dyadic rationals. Here the $2$ comes from halving an interval.

These are two different twos: one counts directions, the other comes from taking midpoints. On the real line they coincide, because Conway's construction has two sides, left and right, corresponding to $+$ and $-$. On the tripod they separate:

#align(center, text(size: 0.9em, table(columns: 3, inset: 5pt, align: (left, left, left),
  table.header([], [*real line*], [*tripod*]),
  [new signs arise by], [halving turns: $plus.minus 1, plus.minus i, dots$], [dividing turns by three: $+, -, |, eta, dots$],
  [new magnitudes arise by], [halving: $1, 1 slash 2, 1 slash 4, dots$], [halving: $1, 1 slash 2, 1 slash 4, dots$],
)))

Halving is already central to Part I, since combination is twice the midpoint (@prop-mid). Each ray of the tripod is a copy of the positive half of the line, so its magnitudes arise in the same way as Conway's positive numbers.

== Surreal magnitudes

The definitions and the algebraic results of @tripod to @powers use only the following operations on magnitudes: addition, subtraction of a smaller magnitude from a larger one, multiplication, division and comparison. They therefore hold verbatim for magnitudes taken from any ordered field. The surreal numbers form an ordered field containing the real numbers, infinite numbers such as $omega$, and infinitesimals such as $epsilon = 1 slash omega$ @onag. The _surreal tripod_ consists of $0$ and the pairs of a sign and a positive surreal magnitude. For example,
$
+omega cm |1 = +(omega - 1), quad +omega cm |omega = 0, quad -epsilon fu |omega = +1, quad (-omega)^3 = +omega^3,
$
and the middle-weight criterion applies unchanged: $(+omega cm |omega) cm -epsilon = -epsilon$, whereas $+omega cm (|omega cm -epsilon) = +epsilon$.

More carries over than the field axioms alone would suggest. The surreal numbers form a real-closed field, so a polynomial that changes sign between two surreal numbers has a root between them; this is all that the proof of @prop-n-arms uses, so the equations $x^N = x cm +1$ still have exactly one root on each ray. The surreal numbers also carry an exponential and a logarithm @gonshor, so the logarithm $(sg, ln m)$ of @def-lg is defined. What does not carry over automatically are the results that use the completeness of $RR$: Mirabelle's theorem (@thm-mirabelle) uses limits, and the classification of power maps uses the continuity of additive maps on $RR$. Over the surreals there are more order-preserving additive maps. Our Lean file fixes the magnitudes to be real numbers, so none of these statements is formalised.

In this light, a system of the kind studied in this paper is determined by two independent choices: a group of signs and an ordered field of magnitudes. Combination, as twice the midpoint on the hedgehog, and fusion, adding signs and multiplying magnitudes, make sense for every choice.

#align(center, text(size: 0.92em, table(columns: 3, inset: 4.5pt, align: (left, left, left),
  table.header([*system*], [*signs*], [*magnitudes*]),
  [the real line], [$ZZ_2$], [$RR$],
  [the triaxial numbers], [$ZZ_3$], [$RR$],
  [with $eta$ (@eta)], [$ZZ_9$], [$RR$],
  [the whole tower], [$ZZ(3^infinity)$], [$RR$],
  [the surreal tripod], [$ZZ_3$], [surreal numbers],
)))

== Three-player games

Conway's numbers arise as values of two-player games, of which Hackenbush is the standard example @winningways: a stalk of $n$ edges of one player's colour is worth $n$ or $-n$, and an edge of one colour with an edge of the other colour on top of it is worth $1 slash 2$. The project's website implements a three-player version, in which each player may cut only edges of their own colour, and experiments with it suggest the following picture.#footnote[The experiments are recorded in the project repository, in `hackenbush/research/SURREALS.md`. They are computational and exploratory, and the statements here should be read as observations rather than theorems.]

- A position consisting of separate single-coloured stalks behaves like the triple $chevron.l a, b, c chevron.r$ of the numbers of red, blue and green edges (the colours of $+$, $-$ and $|$), and adding one edge of each colour does not change the outcome. Projecting the triple onto the tripod gives the flat sum $flatsum(+a, -b, |c)$.
- A position in which an edge of one colour supports an edge of another behaves like a half, as in Conway's theory, only while the third player is absent. With three players, the outcome of a sum is not determined by the outcomes of its parts, because one player can decide which of the other two wins.
- What does behave additively is the triple of two-player values obtained by freezing one colour at a time. For separate stalks these three values sum to $0$; for stacked positions they need not.

A theory of three-player partizan games, with numbers of the form ${L | C | R}$, was developed by Cincotti @cincotti2005 @cincotti2010. It sidesteps the question of a single ordering by introducing three orders, one for each player, each of which is a total order on the numbers. Outcomes are judged in the worst case for each player, who is assumed to face a coalition of the other two, following Propp @propp. The numbers born on day $1$ are $0$ and three new numbers ${0 | | }$, ${ | 0 | }$ and ${ | | 0}$, analogous to $+1$, $-1$ and $|1$. Cincotti shows that every position of three-player Hackenbush is such a number, and that its outcome class is determined by the three two-player Hackenbush positions obtained by merging two of the colours into one. Our experiments freeze a colour where Cincotti merges two; both approaches reduce the three-player game to three two-player games.

#question(name: [Cincotti's numbers and the tripod])[Cincotti's sum is associative and commutative, whereas combination is not associative. Is there a natural map from Cincotti's numbers to the tripod, for instance through the three merged two-player values, under which his sum becomes the flat sum? Which triples of two-player values are realised by finite three-colour Hackenbush positions, and are the numbers born on finite days related to the tripod with dyadic magnitudes?]

// =====================================================================================================
#part("", [Appendices], [The Lean certificate, computed data, contributions and references.])

#counter(heading).update(0)
#set heading(numbering: "A.1")
#in-appendix.update(true)

= The Lean certificate <cert>

#let cert = json("lean/Triaxial.cert.json")

Every statement marked with a dagger #super(sym.dagger), here or in `planar.typ`, is proved in `lean/Triaxial.lean`, and every declaration in that file is cited in one of the two documents or used in the proof of a cited one. The check was made by `python tools/triaxial_cert.py`.

#block(stroke: 0.8pt + luma(120), inset: 10pt, width: 100%, text(size: 0.9em)[
  *Certificate.* File `lean/Triaxial.lean` (SHA-256 #raw(cert.sha256.slice(0, 16))…), checked #cert.date with #cert.lean, Mathlib #raw(cert.mathlib.slice(0, 12)). \
  #cert.theorems theorems and #cert.definitions definitions; #cert.errors errors, #cert.warnings warnings, #cert.sorry uses of `sorry`. \
  Axioms used: #cert.axioms_used.join(", ") #if cert.nonstandard_axioms.len() == 0 [(the three standard axioms of Lean, and no others)]. \
  #cert.results declarations are cited in the two documents; the other #cert.helpers are lemmas used in their proofs.
])

*Companion file.* The results of @sec-galois hold for any number of rays and use Mathlib's cyclotomic fields, so they are proved in a separate file, `lean/Hedgehog.lean`, which is not covered by the certificate above. It compiles with `python tools/build.py lean` without `sorry`, and its main results (`isAut_iff`, `autEquivUnits`, `autEquivGal`, `epow_cm_iff`, `eta_conjugate`, `orbits_nine`, `card_three`, `card_tower`, `two_generates_81`) use only the three standard axioms.

== Index of formalised statements <lean-index>

Each row gives a statement or passage marked with a dagger, and the Lean declarations that prove it. Statements are identified by number; daggers within the text by section and page.

#context {
  set text(size: 0.8em)
  set par(justify: false, first-line-indent: 0em)
  let rows = ()
  for m in query(<leanmark>) {
    let loc = m.location()
    let place-of = if not m.value.inline {
      let figs = query(figure.where(kind: "thm").before(loc))
      if figs.len() == 0 { [] } else {
        let f = figs.last()
        let fl = f.location()
        let sec = counter(heading).at(fl).first()
        let n = counter(figure.where(kind: "thm")).at(fl).first()
        link(fl, [#f.supplement #numbering("1.1", sec, n)])
      }
    } else {
      let h = counter(heading).at(loc)
      link(loc, [Section #numbering("1.1", ..h.slice(0, calc.min(2, h.len()))), p. #loc.page()])
    }
    rows.push(place-of)
    rows.push(m.value.names.map(n => raw(n)).join(", "))
  }
  grid(columns: (8.5em, 1fr), column-gutter: 6pt, row-gutter: 5pt, ..rows)
}

== The structure of the Lean file

#figure(
  image("lean/Triaxial-map.png", width: 80%),
  caption: [The structure of the Lean file. Each declaration is a point on the circle, grouped by section. A curve joins each result to the earlier results (coloured) or definitions (grey) its proof uses. Drawn by `tools/triaxial_map.py`.],
)

Every declaration, by section: cited declarations in black, helper lemmas in grey. Statements in words are in `lean/Triaxial.md`.

#{
  set text(size: 0.78em)
  set par(justify: false, first-line-indent: 0em)
  let secs = ()
  for d in cert.decls { if d.section not in secs { secs.push(d.section) } }
  for s in secs {
    block(above: 0.7em, below: 0.25em, sticky: true, text(weight: "bold", s))
    par(cert.decls.filter(d => d.section == s).map(d =>
      if d.role == "result" { raw(d.name) } else { text(fill: luma(130), raw(d.name)) }).join(h(0.6em)))
  }
}

= Computed data <data>

The following counts are for combinations of $n$ unit numbers $(sg_1, 1), dots, (sg_n, 1)$ in a fixed order, taken over all $3^n$ sequences of signs and all bracketings; they were computed by enumeration (`notes/oeis/bracketings.py`). The first three sequences did not appear in the OEIS @oeis in December 2026, also after dividing by $3$, which every term allows because fusing every term with $-1$ preserves all four properties. The fourth is $ceil(n slash 2)$ for $n <= 11$.

#align(center, text(size: 0.8em, table(columns: 12, inset: 3.5pt, align: center,
  table.header([$n$], [$1$], [$2$], [$3$], [$4$], [$5$], [$6$], [$7$], [$8$], [$9$], [$10$], [$11$]),
  [all bracketings agree], [3], [9], [21], [63], [129], [375], [723], [2007], [3825], [10077], [19485],
  [flat sum equals some bracketing], [3], [9], [21], [45], [93], [279], [975], [3543], [10719], [29445], [75873],
  [distinct bracketing values, in total], [3], [9], [33], [99], [375], [1101], [4161], [12027], [44901], [128613], [473115],
  [most distinct values for one sequence], [1], [1], [2], [2], [3], [3], [4], [4], [5], [5], [6],
  [flat sum is $0$], [0], [6], [6], [18], [90], [150], [420], [1890], [3570], [10206], [42966],
)))

The flat sum of $n$ unit numbers is $0$ exactly when the two largest ray totals are equal. The last row is therefore the sum of the multinomial coefficients $n! slash (a! b! c!)$ over the $a + b + c = n$ whose two largest parts are equal, and it is OEIS A224711, which counts the ballots of $n$ voters, each voting for two of three candidates for two seats, that force a run-off because the second and third places tie. Reading each sign as a voter who votes for the two other signs turns one condition into the other; the two sequences agree for $n <= 14$.

Constants used in the text, with their OEIS entries where they exist:

#align(center, text(size: 0.9em, table(columns: 3, inset: 4pt, align: (left, left, left),
  table.header([*constant*], [*value*], [*OEIS*]),
  [plastic number $rho$, $rho^3 = rho + 1$], [$1.3247179572$], [A060006],
  [$kappa$, $kappa^3 = 1 - kappa$], [$0.6823278038$], [A263719],
  [first zero of $E(|r)$, $2 pi slash (3 sqrt(3))$], [$1.2091995762$], [A248897],
  [largest magnitude of $E$ off the ray of $+$, $e^(-2 pi slash (3 sqrt(3)))$], [$0.2984360592$], [not found],
  [roots of $k^N = 1 - k$ for $N = 4, 5$], [$0.7244919590, 0.7548776662$], [A356032, A075778],
  [root of $k^(6) = 1 - k$], [$0.7780895987$], [not found],
  [root of $k^(7) = 1 - k$], [$0.7965443541$], [not found],
  [root of $k^(8) = 1 - k$], [$0.8116523200$], [not found],
  [root of $k^(9) = 1 - k$], [$0.8243005632$], [not found],
  [root of $k^(10) = 1 - k$], [$0.8350790427$], [not found],
  [roots of $r^N = r + 1$ for $N = 6, dots, 10$], [$1.1347241384, dots, 1.0757660661$], [A230159 to A230163],
)))

= Closed forms of the plastic roots <closed-forms>

This appendix gives the radical expressions for $rho$, $kappa$ and the complex roots of $x^3 = x + 1$, and shows how the forms returned by a computer algebra system reduce to them. Throughout, put
$ a = root(3, 1/2 + sqrt(69)/18), quad b = root(3, 1/2 - sqrt(69)/18). $
Then $a^3 + b^3 = 1$ and $a b = root(3, 1/4 - 69/324) = root(3, 1/27) = 1/3$. (Note $sqrt(23 slash 108) = sqrt(69) slash 18$, so $a$ and $b$ are the two terms of Cardano's formula in @constants.)

== The roots of $x^3 = x + 1$

#proposition[The real root of $x^3 = x + 1$ is $rho = a + b$. The other two roots are
$ z, overline(z) = -(a + b)/2 plus.minus i sqrt(3)/2 (a - b), $
and $abs(z)^2 = a^2 - a b + b^2 = 1 slash rho$.] <prop-cardano-rho>

#proof[
  + $(a + b)^3 = a^3 + b^3 + 3 a b (a + b) = 1 + (a + b)$, so $a + b$ is a real root. The discriminant of $x^3 - x - 1$ is $-23 < 0$, so there is only one real root, and $a + b = rho$.
  + Let $omega = e^(2 pi i slash 3)$. The numbers $omega a$ and $omega^2 b$ have the same cubes as $a$ and $b$, and the same product $a b$, so step 1 applies to $omega a + omega^2 b$ as well. The same holds for $omega^2 a + omega b$. These are the two complex roots.
  + Since $omega = -1/2 + i sqrt(3)/2$, the root $omega a + omega^2 b$ has real part $-(a + b) slash 2$ and imaginary part $sqrt(3) (a - b) slash 2$.
  + So $abs(z)^2 = (a + b)^2 slash 4 + 3 (a - b)^2 slash 4 = a^2 - a b + b^2$.
  + $a^3 + b^3 = (a + b)(a^2 - a b + b^2)$, and the left side is $1$. Hence $a^2 - a b + b^2 = 1 slash (a + b) = 1 slash rho$.
]

== The forms returned by a computer algebra system

A computer algebra system writes the same numbers with $A = root(3, 9 + sqrt(69))$ and $B = root(3, 9 - sqrt(69))$. Since $(9 plus.minus sqrt(69)) slash 18 = 1/2 plus.minus sqrt(69) slash 18$, we have $a = A slash root(3, 18)$ and $b = B slash root(3, 18)$, and $A B = root(3, 81 - 69) = root(3, 12) = 2^(2 slash 3) root(3, 3)$. Its expression for the modulus is
$ abs(z) = sqrt(-2^(2 slash 3) root(3, 3) + (9 - sqrt(69))^(2 slash 3) + (9 + sqrt(69))^(2 slash 3)) / (root(3, 2) dot 3^(2 slash 3)) = sqrt(A^2 - A B + B^2) / root(3, 18) = sqrt(a^2 - a b + b^2), $
which is $1 slash sqrt(rho)$ by @prop-cardano-rho. Here $-2^(2 slash 3)$ means $-(2^(2 slash 3)) = -root(3, 4)$, which equals $root(3, -4)$. It is not $(-2)^(2 slash 3) = root(3, (-2)^2) = root(3, 4)$, which has the opposite sign.

Otoor also obtained the expression
$ v = root(3, 12) / 6 sqrt(root(3, 12) + root(3, 6 (25 - 3 sqrt(69))) + root(3, 6 (25 + 3 sqrt(69)))) approx 1.1923. $
It is not $kappa approx 0.6823$ or $abs(z) approx 0.8688$, but a different number built from $a$ and $b$:

#proposition[$v^2 = a^2 + a b + b^2 = rho^2 - 1/3$, and $v = abs(rho - z) slash sqrt(3)$.]

#proof[
  + $root(3, 12)^2 slash 36 dot root(3, 12) = 12 slash 36 = 1/3 = a b$.
  + $root(3, 12)^2 slash 36 dot root(3, 6 (25 plus.minus 3 sqrt(69))) = root(3, 144 dot 6 (25 plus.minus 3 sqrt(69)) slash 36^3) = root(3, (25 plus.minus 3 sqrt(69)) slash 54)$.
  + $a^2 = root(3, (1/2 + sqrt(69)/18)^2) = root(3, 1/4 + 69/324 + sqrt(69)/18) = root(3, (25 + 3 sqrt(69)) slash 54)$, and likewise $b^2 = root(3, (25 - 3 sqrt(69)) slash 54)$.
  + By steps 1 to 3, $v^2 = a b + b^2 + a^2$.
  + $a^2 + a b + b^2 = (a + b)^2 - a b = rho^2 - 1/3$.
  + By step 3 of the previous proof, $rho - z = 3 (a + b) slash 2 - i sqrt(3) (a - b) slash 2$, so $abs(rho - z)^2 = 9 (a + b)^2 slash 4 + 3 (a - b)^2 slash 4 = 3 (a^2 + a b + b^2) = 3 v^2$.
]

So $v$ differs from $abs(z)$ only in the sign of the term $a b$. Geometrically, $sqrt(3) v$ is the distance from $rho$ to either complex root.

== The root $kappa$

The same method applies to $m^3 + m - 1 = 0$. Put $c = root(3, 1/2 + sqrt(93)/18)$ and $d = root(3, 1/2 - sqrt(93)/18)$, so that $c^3 + d^3 = 1$ and $c d = root(3, 1/4 - 93/324) = -1/3$.

#proposition[$kappa = c + d$, and the complex roots of $m^3 + m - 1$ have modulus $1 slash sqrt(kappa)$.]

#proof[
  + $(c + d)^3 = c^3 + d^3 + 3 c d (c + d) = 1 - (c + d)$, so $c + d$ is a real root of $m^3 + m - 1$.
  + The derivative $3 m^2 + 1$ is positive, so this is the only real root, and $kappa = c + d$. This is the formula of @constants, since $sqrt(31 slash 108) = sqrt(93) slash 18$.
  + The product of the three roots of $m^3 + m - 1$ is $1$, so its complex roots have modulus $1 slash sqrt(kappa) approx 1.2106$. They play no role on the tripod.
]

#heading(numbering: none)[Contributions] <contrib>

This paper is a community effort, and most of its results were found in conversation on the |Pleccation Hub server. Snowval drew the original three-armed number line, and Granderutai runs the server. The following people are credited for specific results, in the order in which those results appear.

#{
  set par(first-line-indent: 0em, hanging-indent: 0em)
  set text(size: 0.95em)
  let c(who, what) = [*#who*: #what \ ]
  c[Lepanem, wilkal and Kali][the sign table of fusion and its alternatives.]
  c[kurbusmax][the reference write-up of the operations.]
  c[Otoor][the notation and definitions of combination, separation, fusion and diffusion; the step-by-step proof of distributivity (@thm-distrib) and the numbered style of proof adopted here; the question of what the plastic numbers say about $eta$ and $mu$, which led to @sec-constant; the draft @otoor from which this paper grew.]
  c[Elisia][the Onze-Hong method: the hedgehog metric; the midpoint description of combination; the middle-weight criterion (@thm-middle); non-expansiveness (@prop-nonexp); the argument for the uniqueness of fusion @ellie.]
  c[Mirabelle][the theorem that no continuous associative addition exists on three rays (@thm-mirabelle) @mirabelle.]
  c[mcbagz and 360Genius][subtracting the smallest total, which became the flat sum.]
  c[Olivia Maxwell][the flat-sum notation, the bracket gap (@thm-gap), the proof of Mirabelle's theorem given here, the ray-pool method, scalar powers, and the flat exponential @olivia.]
  c[Claud][the three-dimensional pictures of combination, and the observation that the last term combined tends to prevail @claud.]
  c[k and Vandell][assimilation @kassim.]
  c[Nicole][multiplication as turns.]
  c[Zappiks][triplication and branching inverses.]
  c[Bravodius and luna][the uniqueness of square roots, the cube roots $eta$ and $mu$ of $-1$, and their powers @bravo.]
  c[maya][the question whether the Galois symmetries of the tower of signs are more than an abstract isomorphism, which led to the action of the Galois group and of the primes (@sec-galois, @sec-primes).]
  c[Bivec2860][the limit definition of the exponential on the tripod (@flatexp).]
  c[Leppy][the rule that reduces the largest term by the sum of the others (@flat).]
  c[Choco][the description of separation as a set-valued function, and the reduction of $x^3 cm +1 = 0$ to $x^3 in 0 se +1$ (@se-rules).]
  c[Elisia V.][the cone of total angle $3 pi$ on which combination extends to all directions @elisia.]
  c[Leon][sign tables and table equations @leontables; the comparison with surreal numbers; the pairing of $kappa$ with $eta$ and the questions about roots and other constants (@roots, @sec-constant); the reading of triaxial numbers as vectors (@vectors); editing this paper.]
}

The Lean formalisation (Appendix A), the computations in Appendix B and much of the drafting were done by Leon with Claude (Anthropic). Errors are the editor's; corrections are welcome on the server or as issues on the repository.

#bibliography("triaxial.bib", title: [References], style: "ieee")
