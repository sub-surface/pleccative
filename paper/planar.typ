// =====================================================================================================
//  Triaxial numbers in the plane.  A community paper of the |Pleccation Hub; the companion of triaxial.typ.
//
//  triaxial.typ keeps the three signs on three rays and adds by combination. This paper lets the rays span a
//  plane and adds as vectors: the result is the Eisenstein integers Z[w], and from there the exceptional
//  lattices and sporadic groups are a short walk. Lean: lean/Plane.lean (the ring Z[w], cited by name),
//  lean/Triaxial.lean (cited with #lean, checked by tools/triaxial_cert.py) and lean/Exponent.lean.
//  Computer checks of the lattice and code facts: notes/sporadic/. Tables are computed when the document
//  compiles. References: triaxial.bib.
//
//  Compile:  typst compile planar.typ
// =====================================================================================================

#import "lib/triaxial-lib.typ": *

// ---------------------------------------------------------------------------------------------- page
#set document(title: "Triaxial numbers in the plane", author: "The |Pleccation Hub community")
#set page(paper: "a4", margin: (x: 2.5cm, top: 2.6cm, bottom: 2.7cm), numbering: "1", number-align: center)
#set text(size: 11pt, lang: "en")
#set par(justify: true, leading: 0.64em, first-line-indent: 1.2em, spacing: 0.8em)
#set enum(indent: 1em, spacing: 0.9em)
#set list(indent: 1em, spacing: 0.8em)
#set heading(numbering: "1.1")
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

// ---------------------------------------------------------------------- theorem-like environments
#let thm-numbering(n) = context numbering("1.1", counter(heading).get().first(), n)
#show figure.where(kind: "thm"): it => block(width: 100%, above: 1.15em, below: 1.15em, breakable: false, align(left, {
  strong[#it.supplement #it.counter.display(thm-numbering)]
  if it.caption != none [ (#it.caption.body)]
  strong[.]
  h(0.4em)
  it.body
}))
#show ref: it => {
  let el = it.element
  if el != none and el.func() == figure and (el.kind == "thm" or el.kind == "question") {
    let loc = el.location()
    let sec = counter(heading).at(loc).first()
    let n = counter(figure.where(kind: el.kind)).at(loc).first()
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
#let remark(body, name: none) = block(width: 100%, above: 1em, below: 1em)[_Remark#if name != none [ (#name)]._ #body]
#let proof(body) = block(width: 100%, above: 0.8em, below: 1.1em, [_Proof._ #body #h(1fr) $square$])
#let case(title, body) = block(width: 100%, above: 0.75em, below: 0.75em, inset: (left: 1em), {
  set par(justify: false)
  [_#title._#h(0.45em)#body]
})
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

// ------------------------------------------------------------------------- computed at compile time
#let mod3(n) = calc.rem(calc.rem(n, 3) + 3, 3)
#let chi3(d) = if mod3(d) == 0 { 0 } else if mod3(d) == 1 { 1 } else { -1 }
#let normE(a, b) = a * a - a * b + b * b
// number of Eisenstein integers of norm n, by brute force and by the divisor formula
#let rbrute(n) = {
  let c = 0
  for a in range(-n - 1, n + 2) { for b in range(-n - 1, n + 2) { if normE(a, b) == n { c += 1 } } }
  c
}
#let rformula(n) = 6 * range(1, n + 1).filter(d => calc.rem(n, d) == 0).map(chi3).sum()
#let isprime(n) = n > 1 and range(2, n).all(d => d * d > n or calc.rem(n, d) != 0)
#let powmod(x, e, p) = { let r = 1; for _ in range(e) { r = calc.rem(r * x, p) }; r }
// the ternary Golay code: generator matrix [I | A]
#let GA = ((0,1,1,1,1,1),(1,0,1,2,2,1),(1,1,0,1,2,2),(1,2,1,0,1,2),(1,2,2,1,0,1),(1,1,2,2,1,0))
#let GROWS = range(6).map(i => range(6).map(j => if i == j { 1 } else { 0 }) + GA.at(i))
#let golay = {
  let words = ()
  for k in range(729) {
    let cs = range(6).map(i => calc.rem(calc.quo(k, calc.pow(3, i)), 3))
    words.push(range(12).map(j => calc.rem(range(6).map(i => cs.at(i) * GROWS.at(i).at(j)).sum(), 3)))
  }
  words
}
#let golay-weights = {
  let w = (:)
  for v in golay { let k = str(v.filter(x => x != 0).len()); w.insert(k, w.at(k, default: 0) + 1) }
  w
}
#let golay-selfdual = GROWS.all(u => GROWS.all(v => calc.rem(range(12).map(j => u.at(j) * v.at(j)).sum(), 3) == 0))
// j^(1/3) = q^(-1/3) E4(q) / prod (1 - q^n)^8, as a power series in q
#let NJ = 7
#let sigma3(n) = range(1, n + 1).filter(d => calc.rem(n, d) == 0).map(d => d * d * d).sum()
#let E4 = range(NJ).map(n => if n == 0 { 1 } else { 240 * sigma3(n) })
#let series-mul(a, b) = range(NJ).map(n => range(n + 1).map(k => a.at(k) * b.at(n - k)).sum())
#let euler8 = {   // prod (1 - q^n)^8, truncated
  let s = range(NJ).map(n => if n == 0 { 1 } else { 0 })
  for n in range(1, NJ) {
    let f = range(NJ).map(k => if k == 0 { 1 } else if k == n { -1 } else { 0 })
    for _ in range(8) { s = series-mul(s, f) }
  }
  s
}
#let series-inv(a) = {
  let b = (1,)
  for n in range(1, NJ) { b.push(-range(1, n + 1).map(k => a.at(k) * b.at(n - k)).sum()) }
  b
}
#let jcube = series-mul(E4, series-inv(euler8))

// ---------------------------------------------------------------------------------------------- title
#align(center, {
  text(size: 22pt, weight: "bold")[Triaxial numbers in the plane]
  v(0.2em)
  text(size: 13pt)[The Eisenstein integers, seen from the tripod]
  v(0.8em)
  text(size: 11pt)[The |Pleccation Hub community]
  v(0.1em)
  text(size: 9.5pt, fill: luma(90))[Edited by Leon, from work by Bravodius, Otoor, Elisia, luna and others \ December 2026]
})
#v(1em)
#block(inset: (x: 2.2em))[
  #set par(first-line-indent: 0em)
  #text(size: 10pt)[
    *Abstract.* The companion paper `triaxial.typ` keeps three signs on three rays and adds by combination, in which numbers on different rays cancel. Here the rays span a plane and numbers add as vectors. Fusion survives unchanged, as multiplication of complex numbers, and the integer points form the _Eisenstein integers_ $ZZ[omega]$. We describe this ring in triaxial language: the three signs are exactly the units congruent to $1$ modulo $sqrt(-3)$, the real $-1$ is the flat sum of $-1$ and $|1$, and every ordinary prime is ramified, split or inert according to its remainder modulo $3$. Residues modulo a prime $p equiv 1 space (mod 3)$ acquire a triaxial sign, their cubic residue character. We then follow the three signs into the exceptional structures of mathematics: an ideal of the ring of the nine signs is the lattice $E_6$, decorating the nine words of the tetracode with triaxial signs gives the $240$ roots of the lattice $E_8$, and the same recipe applied to the ternary Golay code leads to the Mathieu group $M_(12)$, the complex Leech lattice, the Suzuki group and the Monster. The final sections, from the original sketch of this paper, treat $pi$, Euler's formula and the nonagon. None of this uses combination: codes and lattices need an associative addition, which the tripod cannot have.
  ]
]
#v(0.5em)
#outline(depth: 1, title: [Contents])

// =====================================================================================================
= Introduction <intro>

A triaxial number is $0$ or a sign in $ZZ_3$ with a positive magnitude, drawn as a point on one of three rays. In `triaxial.typ` such numbers are added by _combination_, in which numbers on different rays cancel. Combination keeps sums on the rays, at a cost: every number has two opposites, brackets matter, and there is no exponential function. That paper also proves that no continuous associative addition on three rays exists (Mirabelle's theorem). So if we want an associative addition, the sums must leave the rays.

This paper takes that step. Draw the rays in a plane, a third of a turn apart, and add as vectors. Fusion, which adds signs and multiplies magnitudes, is then exactly multiplication of complex numbers, so nothing on that side is lost. Combination is replaced by vector addition, which is associative and gives every number one opposite. The price is that the sum of numbers on different rays lies between the rays.

The integer points of this plane form a classical ring, the Eisenstein integers $ZZ[omega]$, studied by Gauss, Eisenstein and Kummer in connection with cubic reciprocity and Fermat's Last Theorem for cubes @irelandrosen. Our first aim is to describe this ring in triaxial language, with the results that the community's Lean file `lean/Plane.lean` proves. Our second aim is to show where the three signs lead: to the lattice $E_8$ and the Lie algebra of the same name, the Mathieu group $M_(12)$, the Suzuki group and the Monster. Sections 2 to 6 need only the arithmetic of complex numbers. Sections 7 and 8 use lattices, codes, Lie algebras and finite groups; the terms are explained where they first appear, and the statements can be followed without the proofs. These connections run through the _signs_, the group $ZZ_3$, which is also the field $FF_3$, and through the planar ring. They do not run through combination, and the last section of Part 2 explains why they cannot.

*Conventions.* We write $omega = e^(2 pi i slash 3)$ for the point at distance $1$ along the ray of $-$, so that $-1$, $|1$ and $+1$ of `triaxial.typ` become $omega$, $omega^2$ and $1$, and the triaxial number $(sg, m)$ becomes $m omega^sg$. The comments in `lean/Plane.lean` use the other labelling ($omega$ on the ray of $|$); the two conventions differ by the mirror, which exchanges $omega$ and $omega^2$, so every statement translates. We write $theta = omega - omega^2 = sqrt(-3)$, and $N(z) = z overline(z)$ for the norm, so that $N(a + b omega) = a^2 - a b + b^2$. Lean declarations of `Plane.lean` are cited by name in typewriter type, and those of `Triaxial.lean` with a green box.

*Related work.* The arithmetic of $ZZ[omega]$ is classical @irelandrosen. Lattices, codes and their groups are treated in Conway and Sloane @conwaysloane and the ATLAS @atlas; the cyclotomic fields that describe the symmetries of the tower of signs are in Washington @washington. The tripod itself is studied in `triaxial.typ`.

// =====================================================================================================
= From the tripod to the plane <plane>

== Flat sums

A point of the plane can be reached by walking $a$ steps along the ray of $+$, $b$ along the ray of $-$ and $c$ along the ray of $|$:
$
a + b omega + c omega^2, quad quad a, b, c "real".
$
One step along each ray goes nowhere, since $1 + omega + omega^2 = 0$: the three cube roots of $1$ cancel. So $(a, b, c)$ and $(a + t, b + t, c + t)$ name the same point, and every point has exactly one name whose smallest coordinate is $0$: _every point is reached by walking along at most two rays_. This is the planar version of the flat sum of `triaxial.typ`, which pools the magnitudes on each ray and cancels what the three rays have in common. The Lean file calls the triple $(a, b, c)$ a _recipe_; recipes add coordinate by coordinate and are unchanged by adding $1$ to all three coordinates (`recipe_add`, `recipe_shift`).

#figure(
  doodle(size: 240, unit: 24, pts: (
    (armxy(0, 3), $+3$, COL.at(0)), (armxy(1, 2), $-2$, COL.at(1)), (armxy(2, 4), $|4$, COL.at(2)), ((0, 0), $0$, black),
  )),
  caption: [The rays of `triaxial.typ`, drawn in a plane. The triaxial number $(sg, m)$ is the point $m omega^sg$.],
)

== What carries over

*Fusion is multiplication.* For points on the rays, $m omega^s dot n omega^t = m n omega^(s + t)$: plane multiplication adds the turns and multiplies the sizes, which is fusion. In recipe coordinates, multiplying by $omega$ moves every coordinate one ray round (`triplication`), and products of recipes are given by a cyclic convolution (`recipe_mul`).

*Combination is replaced by vector addition.* Vector addition is associative and commutative, and every point has exactly one opposite. Sums of points on different rays land between the rays: $+1$ and $|1$ add to $1 + omega^2 = -omega$, the point opposite the ray of $-$, where combination gives $0$. Conversely, combination is vector addition followed by a _fold_ of the plane onto the tripod (@fig-fold-planar): each ray owns the sector of $120 degree$ around it, a point of that sector folds to the ray, and the boundaries of the sectors, the rays continued through $0$, fold to $0$. `triaxial.typ` derives this from the recipes, where it is the flat sum: add the recipes, then keep the largest coordinate minus the second largest. The real number $-1$ is not on any ray. It is the flat sum of $-1$ and $|1$, the point opposite the ray of $+$ (`neg_one_eq`): $-1 = omega + omega^2$.

#figure(
  fold-figure(sums: ((((0, 5), (2, 7)), $|2$, (7, -6)), (((0, 3), (2, 3)), $0$, (-12, -16)))),
  caption: [The fold that turns vector addition into combination. Each ray owns the shaded sector around it, and every point of a chevron folds to the point where the chevron meets the ray. The vector sum of $+5$ and $|7$ folds to $|2$. The vector sum of $+3$ and $|3$ is $-3 omega$, on the dashed continuation of the ray of $-$, and folds to $0$.],
) <fig-fold-planar>

*Exponentials and turns.* Because vector addition is a group operation, exponentials exist, and because the turns now form a whole circle, magnitudes can be turned into turns. Both are impossible on the tripod (`triaxial.typ`); @euler treats them in the plane.

// =====================================================================================================
= The planar integers <ring>

== The ring

The points $a + b omega$ with integers $a$, $b$ form a ring, the _Eisenstein integers_ $ZZ[omega]$. The Lean file builds it from scratch, as pairs of integers with
$
(a + b omega)(c + d omega) = (a c - b d) + (a d + b c - b d) omega,
$
using $omega^2 = -1 - omega$, and proves the ten laws of a commutative ring (`add_assoc'`, `mul_assoc'`, `left_distrib'` and so on).

The _mirror_ $overline(z)$ exchanges $omega$ and $omega^2$; it is complex conjugation, and $z overline(z) = N(z)$ is an ordinary non-negative integer (`mul_mirror`). The norm is multiplicative, $N(z w) = N(z) N(w)$ (`norm_mul`), and $4 N(a + b omega) = (2 a - b)^2 + 3 b^2$ (`four_norm`), so $N(z) = 0$ only for $z = 0$. No norm leaves remainder $2$ on division by $3$ (`norm_mod_three`).

== Units and signs

#proposition(name: [Six units])[The units of $ZZ[omega]$ are the six numbers of norm $1$: $plus.minus 1$, $plus.minus omega$, $plus.minus omega^2$. In triaxial terms they are the three unit numbers $+1$, $-1$, $|1$ and the three points opposite them.] <prop-units>

This is `norm_eq_one_iff` and `isUnit_iff_norm_one`. The units are the sixth roots of unity, and they come in two families of three. To say which family is the triaxial one, we use the prime $theta = sqrt(-3)$ (`sqrt_neg_three`: $(1 + 2 omega)^2 = -3$, and $1 + 2 omega = omega - omega^2 = theta$).

#proposition(name: [Signs are the units that are $1$ modulo $sqrt(-3)$])[
  Reduction modulo $theta$ is a ring homomorphism $ZZ[omega] -> FF_3$, given by $a + b omega |-> a + b mod 3$. Its kernel is $theta ZZ[omega]$. The units congruent to $1$ are exactly $1$, $omega$, $omega^2$, the three signs; the units congruent to $-1$ are their negatives.
] <prop-signs>

#proof[The quotient $ZZ[omega] slash theta$ has $N(theta) = 3$ elements, so it is $FF_3$. The element $1 - omega$ also has norm $3$, and since $3 = -theta^2$ is the square of a prime up to a unit, every element of norm $3$ is an associate of $theta$; so $theta$ divides $1 - omega$, and $omega equiv 1$. Hence $a + b omega equiv a + b$. The units $1, omega, omega^2$ reduce to $1$, and $-1, -omega, -omega^2$ to $-1 = 2$.]

So the three triaxial signs have a purely arithmetic description inside the plane: they are the units that look like $+1$ to the field with three elements. This observation is the key to @e8.

#figure(
  {
    let u = 23.0
    let S = 270.0
    let c = S / 2
    let P(a, b) = (c + u * (a * calc.cos(30deg) + b * calc.cos(150deg)), c - u * (a * calc.sin(30deg) + b * calc.sin(150deg)))
    box(width: S * 1pt, height: S * 1pt, {
      for k in range(3) {
        place(top + left, line(start: (c * 1pt, c * 1pt), end: ((c + 5.6 * u * calc.cos(ANG.at(k))) * 1pt, (c - 5.6 * u * calc.sin(ANG.at(k))) * 1pt), stroke: 0.7pt + COL.at(k).lighten(45%)))
      }
      for a in range(-8, 9) { for b in range(-8, 9) {
        let (x, y) = P(a, b)
        if calc.pow(x - c, 2) + calc.pow(y - c, 2) > calc.pow(S / 2 - 6, 2) { continue }
        let r = calc.rem-euclid(a + b, 3)
        let rad = if r == 0 { 1.7 } else { 2.9 }
        let dot = if r == 0 { circle(radius: rad * 1pt, fill: luma(150)) } else if r == 1 { circle(radius: rad * 1pt, fill: black) } else { circle(radius: rad * 1pt, fill: white, stroke: 0.8pt + black) }
        place(top + left, dx: (x - rad) * 1pt, dy: (y - rad) * 1pt, dot)
      } }
      for (a, b, k, unitsign, lab, dx, dy) in ((1, 0, 0, 1, $+1$, 6, 4), (0, 1, 1, 1, $-1$, -26, 4), (-1, -1, 2, 1, $|1$, 7, -6),
                                              (-1, 0, 0, -1, [], 0, 0), (0, -1, 1, -1, [], 0, 0), (1, 1, 2, -1, [], 0, 0)) {
        let (x, y) = P(a, b)
        place(top + left, dx: (x - 4.6) * 1pt, dy: (y - 4.6) * 1pt, circle(radius: 4.6pt, fill: if unitsign == 1 { COL.at(k) } else { white }, stroke: 1.5pt + COL.at(k)))
        if lab != [] { place(top + left, dx: (x + dx) * 1pt, dy: (y + dy) * 1pt, box(fill: white, inset: 1pt, text(size: 10pt, fill: COL.at(k), lab))) }
      }
      let (tx, ty) = P(1, 2)
      place(top + left, dx: (tx + 4) * 1pt, dy: (ty - 14) * 1pt, box(fill: white, inset: 1.5pt, text(size: 9pt)[$theta$]))
    })
  },
  caption: [The planar integers by their residue modulo $theta = sqrt(-3)$: small grey dots are the multiples of $theta$ (residue $0$), filled dots have residue $1$, hollow dots residue $2$. The three signs (coloured discs) are the units of residue $1$, and their negatives (coloured rings) the units of residue $2$. The residues colour the triangular lattice so that neighbours always differ. The faint lines are the rays of the tripod.],
) <fig-residues>

== Division and unique factorisation

Division with remainder works as for ordinary integers: for $y eq.not 0$ there are $q$, $r$ with $x = q y + r$ and $N(r) < N(y)$, where $q$ is found by rounding the exact quotient to a nearest lattice point (`div_rem`). So $ZZ[omega]$ is a Euclidean domain, Bézout's identity holds (`bezout`), and factorisation into primes is unique up to units and order.

== How ordinary primes behave

Since a norm is never $2$ modulo $3$, an ordinary prime $p$ behaves in one of three ways.

- $p = 3$ is _ramified_: $3 = -theta^2$, the square of a prime up to a unit.
- $p equiv 2 space (mod 3)$ is _inert_: it is not a norm (`inert`), and it stays prime in $ZZ[omega]$.
- $p equiv 1 space (mod 3)$ _splits_: $p = pi overline(pi)$ for a prime $pi$ of norm $p$ (`split`). For example $7 = (3 + omega)(3 + omega^2)$.

#figure(
  {
    let ps = range(2, 80).filter(isprime).filter(p => calc.rem(p, 3) == 1)
    let rep(p) = {
      let found = none
      for a in range(1, p) { for b in range(1, a) { if found == none and normE(a, b) == p { found = (a, b) } } }
      found
    }
    text(size: 0.9em, table(columns: ps.len() + 1, inset: 4pt, align: center,
      [$p$], ..ps.map(p => [$#p$]),
      [$pi$], ..ps.map(p => { let (a, b) = rep(p); if b == 1 [$#a + omega$] else [$#a + #b omega$] }),
    ))
  },
  caption: [The split primes below $80$ and a prime factor $pi$ of each, with $N(pi) = p$; the other factor is $overline(pi)$. Computed when the document compiles.],
)

== No order, no positive half

The plane has no ordering compatible with its arithmetic. Any "positive" set closed under addition and multiplication that contains $x$ or $-x$ for every $x eq.not 0$ would contain both $1$ and $-1$, since $-1 = omega^2 + (omega^2)^2$ is a sum of squares (`no_ring_order`). More strongly, there is no way to choose one number from each set of six associates $u x$ so that the chosen numbers are closed under both operations (`no_positive_half`): in $ZZ$ the positive integers do this, but here it would make $3$ a square. In triaxial terms, the signs cannot be extended to a sign rule on the whole plane.

== Fermat for cubes

Euler and Gauss proved that $x^3 + y^3 = z^3$ has no solutions in positive integers by working in $ZZ[omega]$ @irelandrosen. The Lean file imports the result from Mathlib (`flt_three`).

// =====================================================================================================
= The colour of a remainder <colour>

The tripod has a second home in modular arithmetic. Let $p$ be a prime with $p equiv 1 space (mod 3)$. Then $3$ divides $p - 1$, and the map
$
x |-> x^((p - 1) slash 3)
$
sends every nonzero residue modulo $p$ to a cube root of unity modulo $p$ (`plecSign_cube`), multiplicatively (`plecSign_mul`). Choosing one primitive cube root of unity $r$ modulo $p$ to play the part of $omega$, every nonzero residue receives a triaxial sign, its _colour_: $+$, $-$ or $|$ as $x^((p - 1) slash 3)$ is $1$, $r$ or $r^2$. The residues of colour $+$ are exactly the nonzero cubes. This is the _cubic residue character_ of number theory.

#figure(
  {
    let colrow(p, r) = range(1, p).map(x => {
      let v = powmod(x, calc.quo(p - 1, 3), p)
      let k = if v == 1 { 0 } else if v == r { 1 } else { 2 }
      signcell(k)
    })
    text(size: 0.85em, grid(columns: 1, row-gutter: 0.8em,
      table(columns: 7, inset: 4pt, align: center, [$x$], ..range(1, 7).map(x => [$#x$]), [mod $7$], ..colrow(7, 2)),
      table(columns: 13, inset: 4pt, align: center, [$x$], ..range(1, 13).map(x => [$#x$]), [mod $13$], ..colrow(13, 3)),
    ))
  },
  caption: [Colours of the nonzero residues modulo $7$ (with $r = 2$) and modulo $13$ (with $r = 3$). Colours multiply like signs, $x$ and $p - x$ have the same colour, and the cubes are the residues of colour $+$.],
)

Since $p$ is odd, $(p - 1) slash 3$ is even and $-1$ has colour $+$ (`plecSign_neg_one`). So $1$ and $-1$ have the same colour and add to $0$: the colours are not closed under addition (`plec_rays_not_closed`). This is the modular counterpart of the impossibility results of `triaxial.typ`: three signs can multiply like $ZZ_3$, but they cannot also add.

The colours obey a reciprocity law, discovered by Eisenstein. Call a prime $pi$ of $ZZ[omega]$ _primary_ if $pi equiv 2 space (mod 3)$. For distinct primary primes $pi$, $rho$ whose norms are not divisible by $3$, the colour of $rho$ modulo $pi$ equals the colour of $pi$ modulo $rho$, where colours are now computed in the fields $ZZ[omega] slash pi$ and $ZZ[omega] slash rho$ @irelandrosen. This _cubic reciprocity_ is to the tripod what quadratic reciprocity is to the two signs of the real line. The colour of the sign $-$ itself, the residue playing the part of $omega$, is $(p - 1) slash 3$ modulo $3$, and in `triaxial.typ` it is the step by which the symmetry of the nine signs named by $p$, its Frobenius element, moves $eta$.

// =====================================================================================================
= The hexagonal lattice <hex>

As a set of points in the plane, $ZZ[omega]$ is the triangular lattice, also called the hexagonal lattice $A_2$. Every point has six nearest neighbours, at the six units, and the disks of radius $1 slash 2$ centred on the lattice points form the densest packing of equal disks in the plane @conwaysloane. Counting points by norm gives a classical formula: the number of $z in ZZ[omega]$ with $N(z) = n$ is
$
r(n) = 6 sum_(d | n) chi(d), quad quad chi(d) = cases(0 & "if" 3 | d, 1 & "if" d equiv 1 space (mod 3), -1 & "if" d equiv 2 space (mod 3)).
$
The six units account for the factor $6$, and $r(n)$ is OEIS A004016, the theta series of $A_2$ @oeis. The table counts the points directly and by the formula; the document refuses to compile if they disagree.

Up to rotation and scaling there are five kinds of lattices in the plane, the two-dimensional Bravais lattices: oblique, rectangular, centred rectangular, square and hexagonal. The signs single out one of them.

#proposition(name: [The lattices of the signs])[
  A lattice in the plane that is mapped to itself by fusion with $-1$, that is, by the rotation through a third of a turn, is a rotated and rescaled copy of $ZZ[omega]$. A lattice mapped to itself by the quarter turn is a rotated and rescaled copy of the square lattice $ZZ[i]$.
] <prop-bravais>

#proof[If a lattice $Lambda$ satisfies $omega Lambda = Lambda$, it is closed under multiplication by every element of $ZZ[omega]$, so it is a finitely generated, torsion-free $ZZ[omega]$-module of rank $1$. Since $ZZ[omega]$ has unique factorisation, every such module is generated by one element, so $Lambda = ZZ[omega] z$ for some $z eq.not 0$, the image of $ZZ[omega]$ under multiplication by $z$. The argument for $ZZ[i]$ is the same.]

#figure(
  grid(columns: 2, column-gutter: 2.5em,
    lattice-figure(((1, 0), (0, 1)), units: (((1, 0), COL.at(0)), ((0, 1), luma(90)), ((-1, 0), luma(90)), ((0, -1), luma(90))), title: [four signs $plus.minus 1, plus.minus i$: square]),
    lattice-figure(((calc.cos(30deg), calc.sin(30deg)), (calc.cos(150deg), calc.sin(150deg))), units: range(3).map(k => ((calc.cos(ANG.at(k)), calc.sin(ANG.at(k))), COL.at(k))), title: [three signs $1, omega, omega^2$: hexagonal]),
  ),
  caption: [The lattices of the turns. The quarter turn preserves the square lattice of the Gaussian integers; the third of a turn, fusion with $-1$, preserves the hexagonal lattice of the planar integers, whose three signs are drawn in colour. The other three Bravais lattices are preserved by neither (@prop-bravais).],
) <fig-bravais>

#{
  let ns = range(1, 22)
  for n in ns { assert(rbrute(n) == rformula(n), message: "r(" + str(n) + ") disagrees") }
  figure(
    text(size: 0.85em, table(columns: ns.len() + 1, inset: 3.5pt, align: center,
      [$n$], ..ns.map(n => [$#n$]),
      [$r(n)$], ..ns.map(n => [$#rbrute(n)$]),
    )),
    caption: [Points of the hexagonal lattice of norm $n$. The zeros are the $n$ with a prime factor $p equiv 2 space (mod 3)$ to an odd power.],
  )
}

// =====================================================================================================
= Symmetries <symmetries>

The ring $ZZ[omega]$, and the field $QQ(omega)$ of fractions of its elements, have exactly two automorphisms: the identity and the mirror. As a lattice in the plane, $ZZ[omega]$ has twelve symmetries fixing $0$: the six rotations by units and the six reflections obtained by composing them with the mirror. Only the mirror and the identity respect multiplication.

This matches `triaxial.typ`, where the mirror is the only symmetry of the tripod, and in its section on the symmetries of the tower of signs (the groups of $3$, $9$, $27$, $dots$ signs) that paper shows why: the automorphism group of the hedgehog with $N$ rays is $(ZZ slash N)^times$, the Galois group of the cyclotomic field $QQ(zeta_N)$. For $N = 3$ this is the group of $QQ(omega)$, with complex conjugation as the mirror.

The two pictures part ways from nine signs on. The field $QQ(zeta_9)$ has six automorphisms, $zeta_9 |-> zeta_9^u$ for $u$ prime to $3$, and the hedgehog with nine rays keeps all six, because combination cannot see angles. The plane can: the automorphism $zeta_9 |-> zeta_9^4$ fixes $omega = zeta_9^3$ but moves a point at $40 degree$ to one at $160 degree$, and the only continuous automorphisms of $CC$ are the identity and complex conjugation. So the tripod keeps the arithmetic symmetries and forgets the geometry, while the plane keeps the geometry and loses all but one of the symmetries.

// =====================================================================================================
= Exceptional lattices from the signs <e8>

Each level of the tower of signs, drawn in the plane, is a ring of integers: $ZZ[omega]$ for the three signs, $ZZ[zeta_9]$ for the nine, where $zeta_9 = e^(2 pi i slash 9)$ is the planar point of $eta$. A ring of integers becomes a lattice under the _trace form_ $"Tr"(x overline(x)) = sum_sigma abs(sigma(x))^2$, the sum running over its embeddings into $CC$. The three signs give the hexagonal lattice $A_2$ of @hex, and the nine signs give $E_6$.

Some vocabulary. A _lattice_ is a set of points in a real vector space consisting of all whole-number combinations of a basis, together with a quadratic form $Q$, the squared length. It is _integral_ if all inner products of its vectors are integers, _even_ if moreover every $Q(x)$ is even, and _unimodular_ if the parallelepiped spanned by a basis has volume $1$, that is, the matrix of inner products of a basis, the _Gram matrix_, has determinant $1$. The vectors of norm $2$ in an even lattice are its _roots_. The root systems that arise in this way are classified: besides the two infinite families $A_n$ and $D_n$ there are exactly three, $E_6$, $E_7$ and $E_8$, of rank $6$, $7$ and $8$, with $72$, $126$ and $240$ roots. The hexagonal lattice $A_2$, with its $6$ roots, belongs to the first family.

== Nine signs give $E_6$

#proposition(name: [$E_6$ from the nine signs])[
  Let $zeta = zeta_9$. With the form $"Tr"(x overline(x)) slash 3$, the ring $ZZ[zeta]$ is $A_2 plus.o A_2 plus.o A_2$. With the form $"Tr"(x overline(x)) slash 9$, the ideal $(1 - zeta) ZZ[zeta]$ is the lattice $E_6^*$, and the ideal $(1 - zeta)^2 ZZ[zeta]$ is the root lattice $E_6$.
] <prop-e6>

#proof[For $ZZ[zeta]$: the trace of $zeta^m$ is $6$, $-3$ or $0$ as $9$ divides $m$, $3$ but not $9$ divides $m$, or neither, so in the basis $1, zeta, dots, zeta^5$ the only nonzero inner products off the diagonal are between $zeta^j$ and $zeta^(j + 3)$, and the Gram matrix divided by $3$ is three copies of the Cartan matrix of $A_2$. For the ideals we compute the Gram matrix in the basis $(1 - zeta)^k zeta^j$, $0 <= j <= 5$ (`notes/sporadic/zeta9.py`). For $k = 2$ it is integral and even after division by $9$, with determinant $3$ and exactly $72$ vectors of norm $2$. A root system of rank at most $6$ with $72$ roots is $E_6$, whose root lattice has determinant $3$, so the roots span the whole lattice and it is $E_6$. For $k = 1$ the scaled lattice has determinant $1 slash 3$ and $54$ shortest vectors, of norm $4 slash 3$: these are the invariants of the dual lattice $E_6^*$, and indeed $(1 - zeta) ZZ[zeta]$ is dual to $(1 - zeta)^2 ZZ[zeta]$ under this form.]

In triaxial terms, the numbers of the nine-sign plane that are multiples of $(+1 - eta)^2$ form $E_6$. The three signs and the nine signs then meet again inside $E_8$, which contains the root system $A_2 times E_6$ as a subsystem of full rank, a standard fact about root systems.

== The tetracode gives $E_8$

The lattice $E_8$ is the densest lattice packing of spheres in eight dimensions @conwaysloane, and by Viazovska's theorem of 2016 the densest packing of all; its $240$ shortest vectors are the root system of the largest exceptional Lie algebra. It can be built from the three signs.

The _tetracode_ is the set of $9$ words $(a, b, a + b, a - b)$ with $a, b in FF_3$. Its eight nonzero words have exactly three nonzero letters, out of four places, and any two words differ in at least three places. Read through @prop-signs, a letter $1$ of a word can be lifted to any of the three signs $1, omega, omega^2$, a letter $2 = -1$ to any of their negatives, and a letter $0$ to any multiple of $theta$.

#figure(
  {
    let hand(w) = box(inset: (x: 2pt), w.map(l => text(fill: COL.at(l), weight: "bold", size: 12pt, signs.at(l))).join(h(4pt)))
    table(columns: 4, inset: 7pt, align: center + horizon, stroke: 0.5pt + luma(170),
      [], [$b = 0$], [$b = 1$], [$b = 2$],
      ..range(3).map(a => ([$a = #a$],) + range(3).map(b => hand((a, b, calc.rem(a + b, 3), calc.rem(a - b + 3, 3))))).flatten())
  },
  caption: [The tetracode $(a, b, a + b, a - b)$, with the letters $0, 1, 2$ written as the signs $+, -, |$. Every hand other than $(+, +, +, +)$ has exactly one $+$, and two hands differ in at least three places. Fusing two hands place by place gives a third.],
) <fig-tetracode>

#theorem(name: [$E_8$ from the tetracode])[
  Let $L$ be the set of $x in ZZ[omega]^4$ whose reduction modulo $theta$ is a word of the tetracode, with the quadratic form $Q(x) = 2/3 sum_i N(x_i)$. Then $L$ is an even unimodular lattice of rank $8$, so it is the lattice $E_8$. Its $240$ roots, the vectors with $Q = 2$, are:
  - the $24$ vectors with one coordinate $theta u$, $u$ a unit, and the others $0$;
  - the $216 = 8 dot 27$ vectors obtained from the eight nonzero tetracode words by putting a sign ($1$, $omega$ or $omega^2$) at each letter $1$, the negative of a sign at each letter $2$, and $0$ elsewhere.
] <thm-e8>

#proof[
  #case[Even][For $z = a + b omega$ we have $N(z) - (a + b)^2 = -3 a b$, so $N(z)$ is congruent modulo $3$ to the square of the reduction of $z$. Hence $sum N(x_i)$ is congruent to the number of nonzero letters of the reduced word, which is $0$ or $3$. So $sum N(x_i)$ is a multiple of $3$ and $Q(x)$ is an even integer.]
  #case[Unimodular][As a lattice in $RR^2$ with the form $N$, $ZZ[omega]$ has Gram determinant $3 slash 4$, so $ZZ[omega]^4$ has $(3 slash 4)^4$. The lattice $theta ZZ[omega]^4$ has all norms multiplied by $3$, so its determinant is $3^8 (3 slash 4)^4$. It has index $9$ in $L$, since $L slash theta ZZ[omega]^4$ is the tetracode, so $L$ has determinant $3^8 (3 slash 4)^4 slash 81 = 3^8 slash 4^4$ for the form $N$, and $(2 slash 3)^8 dot 3^8 slash 4^4 = 1$ for $Q$.]
  #case[$E_8$][An even unimodular lattice of rank $8$ is isomorphic to $E_8$ @conwaysloane.]
  #case[Roots][$Q(x) = 2$ means $sum N(x_i) = 3$. If the reduced word is $0$, every $x_i$ is a multiple of $theta$, with norm $0$ or at least $3$; so exactly one coordinate is $theta u$ with $u$ a unit: $4 dot 6 = 24$ vectors. Otherwise the word has three nonzero letters, the corresponding coordinates have norm at least $1$, and the total $3$ forces them to be units and the fourth coordinate to be $0$. By @prop-signs each unit is a sign or the negative of a sign, as the letter requires, which gives $3^3 = 27$ vectors for each of the $8$ words.]
]

A direct computer count (`notes/sporadic/e8_tetracode.py`) confirms the $240$ roots and finds the inner products of one root with all $240$ to be $-2, -1, 0, 1, 2$ with multiplicities $1, 56, 126, 56, 1$, as they must be for $E_8$.

Fusion has a meaning here too. Multiplying every coordinate by $omega$, that is, fusing every coordinate with $-1$, maps $L$ to itself, because $omega equiv 1$ modulo $theta$. It is a symmetry of $E_8$ of order $3$ that fixes only the zero vector. In this way $E_8$ is a $4$-dimensional lattice over the planar integers, and the triaxial rotation is built into it.

== Two gradings of the Lie algebra $E_8$

A _Lie algebra_ is a vector space with a product $[x, y]$, the _bracket_, that is bilinear, antisymmetric and satisfies the Jacobi identity. The standard example is the space $frak(s l)_n$ of $n times n$ matrices with trace $0$, with $[x, y] = x y - y x$; it has dimension $n^2 - 1$. Killing and Cartan classified the simple Lie algebras over $CC$. Besides four infinite families, among them the $frak(s l)_n$ (type $A_(n - 1)$), there are five exceptional ones, and $E_8$, of dimension $248$, is the largest.

The structure of $E_8$ is recorded by its $240$ roots, the shortest vectors of the lattice $E_8$. As a vector space the Lie algebra is the sum of an $8$-dimensional subspace, the _Cartan subalgebra_, and one line for each root. The bracket of the lines of two roots $r$ and $s$ is the line of $r + s$ if $r + s$ is a root, lies in the Cartan subalgebra if $r + s = 0$, and is $0$ otherwise. So the bracket adds roots.

This makes it possible to sort the Lie algebra by signs. Let $f$ be an additive map from the lattice to $ZZ_3$, for example the sum of the coordinates modulo $3$. Put the Cartan subalgebra and the line of each root $r$ with $f(r) = 0$ into a piece $g_0$, the lines of the roots with $f(r) = 1$ into $g_1$, and those with $f(r) = 2$ into $g_2$. Since the bracket adds roots and $f$ is additive, the bracket of an element of $g_i$ and an element of $g_j$ lies in $g_(i + j)$. The three pieces therefore combine as the three signs do under fusion, with $g_0$ in the role of $+$. Such a splitting is called a _$ZZ_3$-grading_. The construction of @thm-e8 offers two such maps.

The first is the sum of the letters of the tetracode word of $x$. The second extends the signs themselves. The map $sigma(a + b omega) = b mod 3$ is additive on $ZZ[omega]$, and on the three signs it returns their signs as elements of $ZZ_3$: $sigma(1) = 0$, $sigma(omega) = 1$, $sigma(omega^2) = sigma(-1 - omega) = 2$. Applied coordinatewise and summed, it is the _fused sign_ $sigma(x_1) + dots.c + sigma(x_4)$ of a vector $x$.

#proposition(name: [Triaxial gradings of $E_8$])[
  Grading by the sum of the letters gives $E_8 = (E_6 plus.o A_2) plus.o g_1 plus.o g_2$ with dimensions $86 + 81 + 81$. Grading by the fused sign gives $E_8 = A_8 plus.o g_1 plus.o g_2$ with dimensions $80 + 84 + 84$, where $A_8 = frak(s l)_9$.
] <prop-gradings>

#proof[The dimension of $g_i$ is the number of roots of grade $i$, plus $8$ for $g_0$. A computer count over the $240$ roots of @thm-e8 (`notes/sporadic/e8_gradings.py`) gives $78, 81, 81$ roots for the first map and $72, 84, 84$ for the second. The roots of grade $0$ form a root subsystem of the simply laced system $E_8$, hence a simply laced one. For the first map they split into two mutually orthogonal components with $6$ and $72$ roots and total rank $8$; the only simply laced systems with these sizes are $A_2$ and $E_6$. For the second they form a single component of rank $8$ with $72$ roots, and the only simply laced irreducible system of rank $8$ with $72$ roots is $A_8$.]

These are two of the four kinds of elements of order $3$ in the Lie group $E_8$ @kac. The first grading has degree-$0$ part $E_6 plus.o A_2$: the root systems of the three signs (@hex) and of the nine signs (@prop-e6) appear again inside $E_8$. In the second, the grading is the sign of a root, extended additively by $sigma$.

The grading by the fused sign has a further description in terms of the tetracode. The Lie algebra $frak(s l)_9$ consists of $9 times 9$ matrices, so it acts on a space $V$ of dimension $9$. The diagonal matrices act on the nine coordinate directions of $V$ by nine numbers, the _weights_ $u_1, dots, u_9$, and the roots of $frak(s l)_9$ are their differences $u_i - u_j$: the matrix with a single $1$ in row $i$ and column $j$ belongs to the root $u_i - u_j$. The three-fold products of $V$, written $Lambda^3 V$, have the sums $u_i + u_j + u_k$ of three distinct weights as their weights, $binom(9, 3) = 84$ of them.

#proposition(name: [The weights of $frak(s l)_9$ are the tetracode])[
  For a tetracode word $w$, let $u_w = theta^(-1) (omega^(w_1), omega^(w_2), omega^(w_3), omega^(w_4))$: the hand of four signs of @fig-tetracode, divided by $theta$. The $72$ roots of fused sign $0$ are the differences $u_w - u_v$ of distinct words, the $84$ roots of fused sign $1$ are the sums $u_w + u_v + u_x$ of three distinct words, and the roots of fused sign $2$ are their negatives. So the nine words are the weights of $V$, and $g_1 = Lambda^3 V$, $g_2 = Lambda^3 V^*$.
] <prop-weights>

#proof[All three statements are equalities between finite sets of vectors in $QQ(omega)^4$ and were checked exactly (`notes/sporadic/sl9_weights.py`). As a consistency check, $Q(u_w) = 2/3 dot 4 dot 1/3 = 8/9$, the norm of a weight of the standard representation of $frak(s l)_9$, and $sum_w u_w = 0$, since each sign occurs three times in each place of the code.]

So the triaxial structure of $E_8$ is visible on two levels. The grading of the Lie algebra is the fused sign, and the nine weights of its largest graded piece are the nine hands of the tetracode, a code in which the signs themselves are the letters.

The grading by the word has an equally direct description. The letters of $(a, b, a + b, a - b)$ add up to $3 a + b equiv b$, so the grade of a root is the residue modulo $theta$ of its second coordinate. It is $0$ if that coordinate is a multiple of $theta$, $1$ if it is a sign, and $2$ if it is the negative of a sign.

#proposition(name: [The word grading, place by place])[
  The roots of grade $0$ are the $6$ roots with $theta u$, $u$ a unit, in the second place and $0$ elsewhere, which form $A_2$, and the $72$ roots with second coordinate $0$, which form $E_6$. Every root of grade $1$ has a sign in the second place. Its other three coordinates run over a set of $27$ vectors, the same for each of the three signs.
] <prop-word-grading>

#proof[A root of grade $0$ has second coordinate divisible by $theta$. By @thm-e8 that coordinate is then either $theta u$, and the others are $0$, or it is $0$. The roots of the second kind have rank $6$ and form one component with $72$ roots, so they are $E_6$ (computed as in @prop-gradings). A root of grade $1$ has second coordinate congruent to $1$, which by @thm-e8 and @prop-signs is a sign. Its word is $(a, 1, a + 1, a - 1)$ for some $a$, and the other coordinates are lifts of the letters $a$, $a + 1$, $a - 1$, which do not depend on the sign chosen in the second place. One letter is $0$ and two are nonzero, so for each $a$ there are $9$ lifts, $27$ in all.]

The six roots of the $A_2$ are the differences $omega^i - omega^j$ of two signs in the second place, since these are exactly $theta$ times the six units. So $g_1 = W times.o U$, where $W$ is the $3$-dimensional representation of $frak(s l)_3$ whose weights are the three signs, and $U$ is the $27$-dimensional representation of $E_6$, in agreement with the standard decomposition of this grading @kac. The two gradings are therefore built in the same way: the weights of the special linear part are signs. In the grading by the fused sign they are the nine hands of four signs, divided by $theta$; in the grading by the word they are the three signs in one place.

#figure(
  {
    let tri(parts, title) = {
      let W = 200.0
      let c = (100.0, 70.0)
      let L = 46.0
      box(width: W * 1pt, height: 175pt, {
        for k in range(3) {
          let e = (c.at(0) + L * calc.cos(ANG.at(k)), c.at(1) - L * calc.sin(ANG.at(k)))
          place(top + left, line(start: (c.at(0) * 1pt, c.at(1) * 1pt), end: (e.at(0) * 1pt, e.at(1) * 1pt), stroke: 2pt + COL.at(k)))
          let lx = c.at(0) + (L + 30) * calc.cos(ANG.at(k))
          let ly = c.at(1) - (L + 22) * calc.sin(ANG.at(k))
          place(top + left, dx: (lx - 45) * 1pt, dy: (ly - 12) * 1pt, box(width: 90pt, align(center, {
            text(fill: COL.at(k).darken(10%), size: 10pt, parts.at(k).at(0))
            linebreak()
            text(size: 8.5pt, fill: luma(80))[dimension #parts.at(k).at(1)]
          })))
        }
        place(top + left, dx: (c.at(0) - 3) * 1pt, dy: (c.at(1) - 3) * 1pt, circle(radius: 3pt, fill: black))
        place(top + left, dx: 0pt, dy: 160pt, box(width: W * 1pt, align(center, text(size: 9pt, title))))
      })
    }
    grid(columns: 2, column-gutter: 1.2em,
      tri((($frak(s l)_9$, [80]), ($Lambda^3 V$, [84]), ($Lambda^3 V^*$, [84])), [graded by the fused sign]),
      tri((($E_6 plus.o frak(s l)_3$, [86]), ($W times.o U$, [81]), ($W^* times.o U^*$, [81])), [graded by the tetracode word]))
  },
  caption: [The two gradings of the Lie algebra $E_8$ (@prop-gradings, @prop-weights, @prop-word-grading), drawn on the tripod. The ray of each sign carries the part of that grade. The bracket of parts of grades $s$ and $t$ lies in the part of grade $s + t$, as in the sign table of fusion.],
) <fig-gradings>

// =====================================================================================================
= The ternary Golay code and the Monster <golay>

== The ternary Golay code

A _code_ over $FF_3$ is a set of words of a fixed length, with letters $0, 1, 2$, that is closed under adding two words letter by letter modulo $3$. Codes are designed so that any two words differ in many places, which lets a reader correct errors. The tetracode, with $9$ words of length $4$, is a small example. Its best-known larger relative is the _extended ternary Golay code_, introduced by Golay in 1949. It is the set of words of length $12$ over $FF_3$ spanned by the rows of $(I_6 | A)$, where
$
A = mat(0,1,1,1,1,1; 1,0,1,2,2,1; 1,1,0,1,2,2; 1,2,1,0,1,2; 1,2,2,1,0,1; 1,1,2,2,1,0).
$
Read the letters as triaxial signs, $0$ as $+$, $1$ as $-$ and $2$ as $|$. Then the code is a set of #golay.len() _hands_ of twelve signs, closed under fusing two hands place by place and under the mirror. Computed when the document compiles: its words have #golay-weights.keys().map(k => [#golay-weights.at(k) of weight #k]).join(", "), where the weight is the number of signs other than $+$, so any two hands differ in at least $6$ places; and the generator rows are orthogonal to each other and to themselves under the dot product modulo $3$. Hence every word is orthogonal to every word, and since the code has $3^6$ words, the largest number this allows in length $12$, the code is _self-dual_.#{ assert(golay-selfdual, message: "Golay generator rows not orthogonal") }

The symmetries of the code that permute the twelve places and mirror some of them form the group $2 dot M_(12)$, a double cover of the Mathieu group $M_(12)$ of order $95 thin 040$, one of the $26$ sporadic simple groups @conwaysloane @atlas. The finite simple groups are the building blocks of all finite groups, and all but $26$ of them belong to infinite families; the $26$ exceptions are the _sporadic_ groups. In triaxial terms, $2 dot M_(12)$ is the group of ways to rearrange twelve places and mirror some of them that send every hand of the code to a hand of the code.

== The complex Leech lattice, Suzuki and the Monster

The construction of @thm-e8, applied to the ternary Golay code instead of the tetracode and refined by a condition on the sum of the coordinates, gives the _complex Leech lattice_, a $12$-dimensional lattice over $ZZ[omega]$ whose underlying real lattice is the Leech lattice in $24$ dimensions @conwaysloane. The Leech lattice plays the role in $24$ dimensions that $E_8$ plays in $8$: it is even, unimodular, and has no vectors of norm $2$, and its symmetry group gave rise to three sporadic groups. Its symmetries over $ZZ[omega]$ form the group $6 dot "Suz"$, a cover of the sporadic Suzuki group, and they include multiplication by $omega$, fusion with $-1$ in every coordinate. The Monster, the largest sporadic group, with about $8 dot 10^53$ elements, contains $3^(1 + 12) dot 2 "Suz" dot 2$ as a maximal subgroup @atlas. This subgroup consists of the elements of the Monster that map the group generated by a certain element of order $3$ to itself. So there is a chain
$
"three signs" -> "ternary Golay code" -> "complex Leech lattice" -> "Suz" -> "Monster".
$
We have checked the code facts above by computation but take the lattice and group facts from the literature; the explicit form of the sum condition, and a description of the Leech lattice's $196 thin 560$ minimal vectors in terms of signs, are left as @q-leech.

== A cube root of $j$

Monstrous moonshine begins with the modular function $j(tau) = q^(-1) + 744 + 196 thin 884 q + dots.c$, where $q = e^(2 pi i tau)$. A _modular function_ is a function of $tau$ in the upper half-plane that is unchanged under $tau |-> tau + 1$ and $tau |-> -1 slash tau$, and $j$ is the basic one: every other is a rational function of it. McKay observed in 1978 that $196 thin 884 = 1 + 196 thin 883$, where $196 thin 883$ is the smallest dimension in which the Monster acts by matrices. The later coefficients are also sums of such dimensions, and Borcherds proved in 1992 that this is no coincidence. Its cube root has integer coefficients too, and is built from $E_8$: the theta series of $E_8$, which counts its vectors by norm ($1$ of norm $0$, $240$ of norm $2$, $2160$ of norm $4$, and so on), is the Eisenstein series $E_4 = 1 + 240 q + 2160 q^2 + dots.c$, and $j = E_4^3 slash Delta$ with $Delta = q product (1 - q^n)^24$, so
$
j^(1 slash 3) = E_4 / (q^(1 slash 3) product_(n >= 1) (1 - q^n)^8) = q^(-1 slash 3) (#range(5).map(n => if n == 0 { str(jcube.at(0)) } else if n == 1 { str(jcube.at(1)) + " q" } else { str(jcube.at(n)) + " q^" + str(n) }).map(t => eval(t, mode: "math")).join($+$) + dots.c),
$
computed when the document compiles. The coefficient $#jcube.at(1)$ is the dimension of the Lie algebra $E_8$, and $#jcube.at(2) = 1 + 248 + 3875$ is a sum of dimensions of irreducible representations of it.

This series is itself a moonshine function. For each element $g$ of the Monster, Thompson considered the series $T_g$ obtained from $j - 744$ by replacing each dimension with the trace of $g$ in the corresponding representation; for $g = 1$ it is $j - 744$ itself, and it depends only on the conjugacy class of $g$. With $q$ replaced by $q^3$, our series is the McKay–Thompson series of the class 3C of the Monster, $T_(3 C)(tau) = j(3 tau)^(1 slash 3)$ (OEIS A007245 @oeis). An element of class 3C commutes with a subgroup $3 times "Th"$, where $"Th"$ is the sporadic Thompson group, and $"Th"$ is a subgroup of the Chevalley group $E_8 (FF_3)$, the group of symmetries of the Lie algebra $E_8$ when its numbers are taken modulo $3$. So the Thompson group acts on a $248$-dimensional space over the field with three elements @atlas. The number $248$ thus meets the three signs twice: as the dimension of $E_8$, whose lattice @thm-e8 builds from the tetracode over $FF_3$, and as the dimension of the Lie algebra over $FF_3$ on which the Thompson group acts. The next subsection compares the two directly.

== The triaxial rotation and the Thompson group <sec-thompson>

The Thompson group does not act on $E_8$ over $CC$. It acts on the Thompson–Smith lattice, an even unimodular lattice of dimension $248$, and preserves the Lie bracket of $E_8$ only after reduction modulo $3$ @conwaysloane. A comparison with the triaxial picture must therefore take place over $FF_3$. There the three signs coincide: $omega equiv 1$ modulo $theta$ (@prop-signs). The gradings of @prop-gradings multiply the piece $g_i$ by $omega^i$, so modulo $theta$ they become the identity and leave nothing to compare.

The rotation of the lattice survives. Fusing every coordinate with $-1$, that is, multiplying it by $omega$, is a symmetry $w$ of $E_8$ of order $3$ that fixes only the zero vector (@thm-e8 and the remark after it). It permutes the $240$ roots in $80$ cycles of length $3$, and it can be lifted to the Lie algebra: the map that sends the line of each root $r$ to the line of $w(r)$, with a suitable sign, and acts on the Cartan subalgebra as $w$, preserves the bracket and has order $3$. Over $CC$ its fixed vectors form a subalgebra of dimension $80$, one for each cycle of roots, so it is conjugate to the automorphism of the grading by the fused sign, whose degree-$0$ part $frak(s l)_9$ has dimension $80$; the four kinds of elements of order $3$ have degree-$0$ parts of different dimensions, $80$, $86$, $92$ and $134$ @kac.

Over $FF_3$ the lift becomes a _unipotent_ element $x$: since $x^3 = 1$ and $3 = 0$, $(x - 1)^3 = x^3 - 1 = 0$. Such an element is described, up to a change of basis, by its _Jordan type_, the sizes of the blocks of its Jordan normal form, which are at most $3$. Each cycle of three roots gives one block of size $3$. On the Cartan subalgebra, $(x - 1)^2$ is multiplication by $(omega - 1)^2 = -3 omega equiv 0$, and $x - 1$ has rank $4$, so there are four blocks of size $2$.

#proposition(name: [The rotation modulo $3$])[
  The triaxial rotation of $E_8$, lifted to the Lie algebra over $ZZ$ and reduced modulo $3$, is an element of $E_8 (FF_3)$ of order $3$ with Jordan type $3^80 2^4$ on the $248$-dimensional Lie algebra. The Thompson group, acting on its $248$-dimensional module over $FF_3$, contains elements of order $3$ of exactly this Jordan type.
] <prop-thompson>

#proof[For the rotation we construct the Lie algebra over $ZZ$ from the lattice of @thm-e8 with the Frenkel–Kac cocycle, choose the signs of the lift, and check that the lift preserves every bracket of root vectors and that its cube is the identity. Its Jordan type is then computed from the ranks of $x - 1$ and $(x - 1)^2$ modulo $3$ (`notes/thompson/rotation_lift.py`). For the Thompson group we use the two standard generators of its $248$-dimensional representation over $FF_3$ from the online ATLAS of Group Representations @atlasrep. A random search among products of the generators gives elements of order $3$ of three Jordan types, $3^78 1^14$, $3^79 2^2 1^7$ and $3^80 2^4$; the last occurs, for example, as the fourth power of an element of order $12$ (`notes/thompson/jordan3.py`).]

Two elements with the same Jordan type are conjugate by an invertible $248 times 248$ matrix over $FF_3$. The proposition does not show that the matrix can be chosen to preserve the Lie bracket. If it can, then the Thompson group contains a conjugate of the triaxial rotation: the symmetry that turns every coordinate of $E_8$ by a third of a turn would be one of the symmetries of the Thompson group, after the three signs have been collapsed to one. This is @q-thompson.

== The role of combination

Everything in this section uses two structures: the signs as the field $FF_3$, for the codes, and the planar ring $ZZ[omega]$, for the lattices. Combination plays no part. A code is a subgroup of a group of words and a lattice is a subgroup of a vector space, so both need an associative addition, and `triaxial.typ` proves that the tripod has none. The exceptional objects are reached from the signs and from the plane, not from combination.

// =====================================================================================================
= Euler, $pi$ and the nonagon <euler>

The rest of this paper is the original sketch, which first motivated the move to the plane: what happens to Euler's identity, to $2^(|1)$ and to Fibonacci numbers when the turns form a whole circle.

== Euler's identity is already on the rays

$e^(i pi) = -1$ says that half a turn is a number; it needs $pi$ only because a half turn is measured round a circle. On the rays _a third of a turn is already a number_, $-1$, with $-1 fu -1 fu -1 = +1$: the rays come with their own $e^(2 pi i slash 3)$ built in. And $e^(i pi) + 1 = 0$, "the two square roots of $1$ cancel", has the triaxial version _the three cube roots of $+1$ cancel_: $+1$, $-1$ and $|1$, counted together as a flat sum, make $0$. With brackets it depends on the order: $(+1 cm -1) cm |1 = |1$.

== Sizes into turns: where $pi$ comes in, and what $2^(|1)$ is

Can a power of $2$ point anywhere but $+$? On the rays, no; on the circle, yes; and $eta$ and $mu$ come close.

*On the rays: no.* For $2^(|1)$ to be a turned $2$, the exponent would have to turn a size ($ln 2$) into a turn. `triaxial.typ` proves that this is impossible with three signs, and with nine, or $27$, or any finite level of the tower of signs: $x = N dot (x slash N)$, and $N$ times any sign is $+$. #lean("no_size_to_sign", "power_keeps_positive") So every power of a positive number is positive, however many levels are added.

*On the circle: yes.* Once the turns form a whole circle, a size can become a turn: $e^(i theta)$ does this, and it is the first place $pi$ is needed. #lean("circle_turns") So $pi$ appears exactly when sizes are allowed to become turns. In the plane, Bravodius's $2^(|1) = e^((ln 2) P)$ is
$
2^(|1) = 1 / sqrt(2) "turned" 34.4 degree "towards" |, quad "about" 29% "of the way to the" | "ray".
$

*With $eta$: approximately, never exactly.* Each level of the tower of signs has a nearest sign to that direction. The nine signs already do well: the nearest is $|mu$ (sign $8 slash 3$, that is $-1 slash 3$), $5.6 degree$ away. The angle is $(sqrt(3) ln 2) slash (4 pi)$ of a turn, which by the Gelfond–Schneider theorem is not a fraction, so no level of the tower ever hits it; each level gets closer:

#grid(columns: (1fr, auto), align: horizon, column-gutter: 1em,
  text(size: 0.9em, table(columns: 3, inset: 5pt, align: center,
    table.header([*signs*], [*nearest sign*], [*off by*]),
    [$3$], [$0$ ($+$)], [$34.4 degree$],
    [$9$], [$-1 slash 3$ ($|mu$)], [$5.6 degree$],
    [$27$], [$-3 slash 9 = -1 slash 3$], [$5.6 degree$],
    [$81$], [$-8 slash 27$], [$1.16 degree$],
    [$243$], [$-23 slash 81$], [$0.32 degree$],
    [$729$], [$-70 slash 243$], [$0.17 degree$],
  )),
  box(width: 170pt, height: 170pt, {
    place(top + left, rays(9, size: 170, len: 60, col: k => if k == 8 { ninecol(k) } else if calc.rem(k, 3) == 0 { COL.at(calc.quo(k, 3)) } else { luma(200) }, lab: k => if calc.rem(k, 3) == 0 or k == 8 { ninename.at(k) } else { [] }, thick: k => if calc.rem(k, 3) == 0 { 1.8pt } else { 0.8pt }))
    let a = 30deg - 34.394deg
    let r = 60 / calc.sqrt(2)
    place(top + left, line(start: (85pt, 85pt), end: ((85 + r * calc.cos(a)) * 1pt, (85 - r * calc.sin(a)) * 1pt), stroke: (paint: black, dash: "dashed", thickness: 1pt)))
    place(top + left, dx: (85 + r * calc.cos(a)) * 1pt - 3pt, dy: (85 - r * calc.sin(a)) * 1pt - 3pt, circle(radius: 3pt, fill: black))
    place(top + left, dx: (85 + r * calc.cos(a)) * 1pt - 4pt, dy: (85 - r * calc.sin(a)) * 1pt + 5pt, text(size: 9pt)[$2^(|1)$])
  }),
)

So $eta$ and $mu$ point $2^(|1)$ in roughly the right direction, but only the full circle holds it, and the full circle is where $pi$ lives. Its size is exactly $1 slash sqrt(2)$, which is proved in `lean/Exponent.lean`.

== Euler's formula needs the plane

Euler's formula $e^(i theta) = cos theta + i sin theta$ comes from a series, and a series needs an addition in which brackets do not matter: the plane, not the rays. Bravodius did exactly this with $3 times 3$ matrices: $P$ moves each ray to the next, $P^3 = I$, and
$
e^(x P) = F_0(x) I + F_1(x) P + F_2(x) P^2, quad F_k (x) = sum_(n equiv k space (mod 3)) x^n / n!.
$
At $x = ln 2$ this is $2^(|1) approx #num(Fk(0, L2), d: 5) I + #num(Fk(1, L2), d: 5) P + #num(Fk(2, L2), d: 5) P^2$. The three coefficients add up to exactly $2$, and they obey a cubic Pythagoras, $F_0^3 + F_1^3 + F_2^3 - 3 F_0 F_1 F_2 = 1$ (here #num(calc.pow(Fk(0, L2), 3) + calc.pow(Fk(1, L2), 3) + calc.pow(Fk(2, L2), 3) - 3 * Fk(0, L2) * Fk(1, L2) * Fk(2, L2), d: 10)), the three-rayed cousin of $cos^2 + sin^2 = 1$. The left side is the norm form of the recipe $(F_0, F_1, F_2)$, the determinant of the circulant matrix it defines.

#figure(
  stack(spacing: 6pt,
    plot(((x => Fk(0, x), COL.at(0)), (x => Fk(1, x), COL.at(1)), (x => Fk(2, x), COL.at(2))), -3, 2.1, -3.2, 3.4, w: 380, h: 200),
    text(size: 0.9em)[#text(fill: COL.at(0))[$F_0$] #h(1em) #text(fill: COL.at(1))[$F_1$] #h(1em) #text(fill: COL.at(2))[$F_2$]]),
  caption: [The three parts of $e^(x P)$. They play the roles of $cos$ and $sin$, and their derivatives cycle like them: $F'_0 = F_2$, $F'_1 = F_0$, $F'_2 = F_1$.],
)

*The triaxial Euler formula.* Let $K = (P - P^2) slash sqrt(3)$. Then
$
e^((2 pi slash 3) K) = P, quad quad e^(2 pi K) = I.
$
A third of a turn is the exponential of $2 pi slash 3$ times $K$, just as $e^(i theta)$ turns by $theta$, and a whole turn is the exponential of $2 pi$ (checked numerically to $12$ decimal places). $K$ is the triaxial $i$ of the plane: in the complex picture it becomes exactly $i$, and $K sqrt(3) = P - P^2$ is the matrix of $theta = omega - omega^2$.

== Euler from the Fibonacci side

Binet's formula and Euler's formula are the same machine. Put them side by side:
$
F_n = (phi^n - psi^n) / (phi - psi), quad quad quad (sin n theta) / (sin theta) = (z^n - overline(z)^n) / (z - overline(z)), quad z = e^(i theta).
$
Both say that a two-step rule has two geometric solutions; subtract them and divide by the gap.

#align(center, text(size: 0.9em, table(
  columns: 4, align: center + horizon, inset: 5pt,
  table.header([], [*rule*], [*its two roots*], [*roots multiply to*]),
  [Fibonacci], [$x_(n+2) = x_(n+1) + x_n$], [$phi, psi$: on the line], [$-1$],
  [turning by $theta$], [$x_(n+2) = 2 cos theta dot x_(n+1) - x_n$], [$e^(plus.minus i theta)$: on the circle], [$+1$],
)))

The only difference is that one sign, $-1$ against $+1$, and $i$ converts one into the other: $F_n = i^(n-1) U_(n-1)(-i slash 2)$, where $U_(n-1)(cos theta) = sin n theta slash sin theta$. Fibonacci is Euler's sine at an imaginary angle (check: $n = 3$ gives $i^2 dot (-2) = 2 = F_3$).

*Where $phi$ meets $pi$.* The golden ratio is the pentagon's number,
$
phi = 2 cos (pi / 5) = e^(i pi slash 5) + e^(-i pi slash 5).
$
#lean("gold_eq_two_cos") Every number $2 cos theta$ has a partner, $2 cos 2 theta = (2 cos theta)^2 - 2$: the doubling map $T(x) = x^2 - 2$. On the golden pair it is a swap, $phi - 1 arrow.r.long.bar -phi arrow.r.long.bar phi - 1$: two rays, like the two signs of the real line. #lean("gold_double")

*The three-rayed version is the nonagon.* Take ninths of a turn, the directions of $eta$, and the numbers $theta_k = 2 cos(2 pi k slash 9)$. Doubling cycles three of them,
$
theta_1 arrow.r.long.bar theta_2 arrow.r.long.bar theta_4 arrow.r.long.bar theta_8 = theta_1, quad quad theta_1 approx 1.532, quad theta_2 approx 0.347, quad theta_4 approx -1.879,
$
and they are the three roots of $x^3 - 3 x + 1 = 0$, as $phi - 1$ and $-phi$ are the two roots of $x^2 + x - 1 = 0$. #lean("nona", "nona_double", "nona_cycle", "nona_cubic") Where the pentagon gives a pair of numbers swapped by doubling, the nonagon gives a triple turned by doubling. The triple comes from $eta$: $theta_k = eta^k + eta^(-k)$ when $eta$ is drawn in the plane, and doubling walks the six ninths that are not old rays in one cycle, $eta -> mu -> -eta -> |mu -> |eta -> -mu -> eta$. In the language of `triaxial.typ`, doubling is the symmetry $u = 2$ of the nine-rayed hedgehog, which generates all six of its symmetries; its square $u = 4$ is the symmetry that fixes the three old rays and sends $eta$ to $-eta$.

// =====================================================================================================
= Open questions <questions>

#question(name: [Lean])[Formalise @thm-e8: the tetracode lattice is even and unimodular, and has $240$ roots of the stated form. The root count is a finite computation.]

#question(name: [Leech from signs])[Write down the complex Leech lattice explicitly as the lift of the ternary Golay code, with its condition on the sum of the coordinates, and describe its $196 thin 560$ minimal vectors in terms of triaxial signs, as @thm-e8 does for $E_8$.] <q-leech>

#question(name: [Thompson])[Is the reduction modulo $3$ of the triaxial rotation (@prop-thompson) conjugate in $E_8 (FF_3)$ to an element of the Thompson group? The Jordan types agree. A proof could use the classification of unipotent classes of $E_8$ in characteristic $3$ and their Jordan types on the Lie algebra, or compute the Lie bracket in the ATLAS basis and test conjugacy directly. If the answer is yes, which conjugacy class of the Thompson group is it, and does its centraliser see the tetracode?] <q-thompson>

#question(name: [Combination on codes])[Does combination, applied place by place or through the flat sum of a hand, interact with the ternary Golay code in any structured way? A first test found that $22$ of the $729$ hands have flat sum $0$, which looks like noise.]

#question(name: [Higher levels])[@prop-e6 finds $E_6$ among the ideals of the nine-sign ring. Which lattices do the ideals $(1 - zeta)^k ZZ[zeta]$ of the $27$-sign ring give, in rank $18$, and is there a pattern up the tower of signs? A proof of @prop-e6 without a computer, and in Lean, would also be welcome.]

#question(name: [Colours and reciprocity])[State cubic reciprocity entirely in the language of colours and signs, and check it in Lean for small primes.]

#bibliography("triaxial.bib", title: [References], style: "ieee")
