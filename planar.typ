// =====================================================================================================
//  Triaxial numbers in the plane: a sketch.  A community document (|Pleccation Hub).
//  The companion of triaxial.typ, which stays on the three axes. Here the three arms sit in a plane, sums of
//  different directions are new points, and pi, Euler and 2^|1 are native. Lean: lean/Triaxial.lean
//  (cited with #lean), lean/Plane.lean and lean/Exponent.lean.
//  Compile:  typst compile planar.typ
// =====================================================================================================

#import "triaxial-lib.typ": *

#set text(size: 17pt)
#set page(height: auto, margin: 1.6cm)
#set par(first-line-indent: 1.5em, linebreaks: "optimized", justify: false)
#set enum(indent: 1.5em)
#set list(indent: 1.5em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => { if it.numbering != none { pagebreak(weak: true) }; v(0.4em); it; v(0.2em) }

#align(center)[
  #text(size: 30pt)[*Triaxial numbers in the plane*] \
  #v(2pt)
  #text(size: 14pt)[A sketch: the companion of `triaxial.typ`] \
  #text(size: 12pt, fill: luma(90))[Bravodius · Leon · Otoor · Elisia · luna · and the Discord]
]

#v(0.6em)
#outline(depth: 1, title: [Contents])

#aside[*Status.* This is a sketch, not a finished account. `triaxial.typ` stays on the three axes and finds two walls there; this document goes past them on purpose. The facts about turning, $phi$, $cos$ and the nonagon are proved in `lean/Triaxial.lean`; the size of $2^(|1)$ in `lean/Exponent.lean`; the matrix exponentials are computed, not proved. The planar number system itself (`lean/Plane.lean`) is the Discord's older construction and will be linked in as this document grows.]

= Three arms in the plane

Draw the three arms in a plane, a third of a turn apart, and write $omega$ for the unit step along the $-$ arm, so $omega^3 = 1$. A point of the plane is a *flat sum*
$
a + b omega + c omega^2, quad quad a, b, c "real",
$
where $1 + omega + omega^2 = 0$: one step along each arm goes nowhere (the three cube roots of $+1$ cancel). So $(a, b, c)$ and $(a + t, b + t, c + t)$ are the same point, and every point has one representative with its smallest coordinate $0$: *a point is reached by walking along at most two arms*.

#figure(
  doodle(size: 240, unit: 24, pts: (
    (armxy(0, 3), $+3$, COL.at(0)), (armxy(1, 2), $-2$, COL.at(1)), (armxy(2, 4), $|4$, COL.at(2)), ((0, 0), $0$, black),
  )),
  caption: [The arms of `triaxial.typ`, now drawn in a plane. A triaxial number $(sg, m)$ is the point $m omega^sg$ on its arm.],
)

*What carries over, and what changes.*
- *Fusion is native.* $m omega^s dot n omega^t = m n omega^(s + t)$: plane multiplication of two arm points *is* fusion, add the turns and multiply the sizes. Every arm point is a rotate-and-scale, and so is every point of the plane.
- *Combination is replaced by vector addition.* Vector addition is associative, every point has *one* opposite, and the sum of points on different arms lands *between* the arms: $+1$ and $|1$ add to $-omega$, the point opposite the $-$ arm, where the tug of war says $0$. On the axes, the Onze-Hong method's theorem makes the tug of war the only option; in the plane there is room to move off the arms, and the brackets stop mattering.
- *The walls come down.* Vector addition is a group, so exponentials exist (Wall 1 is gone), and the turns form a whole circle, so sizes can become turns (Wall 2 is gone). The rest of this document is what lives there.

= Euler's identity is already on the axes

$e^(i pi) = -1$ says that half a turn is a number; it needs $pi$ only because a half turn is measured round a circle. On the axes *a third of a turn is already a number*, $-1$, with $-1 fu -1 fu -1 = +1$: the axes come with their own $e^(2 pi i slash 3)$ built in. And $e^(i pi) + 1 = 0$, "the two square roots of $1$ cancel", has the triaxial version *the three cube roots of $+1$ cancel*: $+1$, $-1$ and $|1$, counted together as a flat sum, make $0$. (With brackets it depends on the order, $(+1 cm -1) cm |1 = |1$. The flat sum is the $(0, 0, 0)$ on the Discord's 3D graphs.)

= Sizes into turns: where $pi$ comes in, and what $2^(|1)$ is

Can a power of $2$ point anywhere but $+$? On the axes, no; on the circle, yes; and $eta$ and $mu$ come close.

*On the axes: no.* For $2^(|1)$ to be a turned $2$, the exponent would have to turn a *size* ($ln 2$) into a *turn*. `triaxial.typ` (Section 6) proves that's impossible with three signs, and with nine, or $27$, or any finite level of the $eta$ tower: $x = N dot (x slash N)$, and $N$ times any sign is $+$. #lean("no_size_to_sign", "power_keeps_positive") So *every power of a positive number is positive*, however many $eta$s we add.

*On the circle: yes.* Once the turns form a whole circle, a size can become a turn: that is exactly what $e^(i theta)$ does, and it is the first place $pi$ is needed (half a turn is $pi$, not $0$). #lean("circle_turns") So *$pi$ appears exactly when sizes are allowed to become turns*. In the plane, Bravodius's $2^(|1) = e^((ln 2) P)$ is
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

= Euler's formula needs the plane

Euler's *formula* $e^(i theta) = cos theta + i sin theta$ comes from a series, and a series needs an addition where brackets don't matter: the plane, not the axes. Bravodius did exactly this with $3 times 3$ matrices: $P$ moves each axis to the next, $P^3 = I$, and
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

= Euler from the Fibonacci side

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

*The three-armed version is the nonagon.* Take ninths of a turn (signs in thirds, the directions of $eta$, `triaxial.typ` Section 7), and the numbers $theta_k = 2 cos(2 pi k slash 9)$. Then doubling *cycles three of them*:
$
theta_1 arrow.r.long.bar theta_2 arrow.r.long.bar theta_4 arrow.r.long.bar theta_8 = theta_1, quad quad theta_1 approx 1.532, quad theta_2 approx 0.347, quad theta_4 approx -1.879,
$
and they are the three roots of $x^3 - 3 x + 1 = 0$, as $phi - 1$ and $-phi$ are the two roots of $x^2 + x - 1 = 0$. #lean("nona", "nona_double", "nona_cycle", "nona_cubic") So where the pentagon gives a pair of numbers swapped by doubling, the nonagon gives a *triple turned* by doubling. That is the shadow of $eta$ on the real sizes: $theta_k = eta^k + eta^(-k)$ when $eta$ is drawn in the plane, and doubling walks the six ninths that aren't old axes in one cycle, $eta -> mu -> -eta -> |mu -> |eta -> -mu -> eta$.
