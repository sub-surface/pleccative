// constants.typ -- Constants of the tripod: a supplement to triaxial.typ.
//  Compile:  typst compile paper/constants.typ   (from the repo root)
#import "lib/triaxial-paper.typ": *

#show: paper.with(title: "Constants of the tripod")

#let PHI = (1 + calc.sqrt(5)) / 2
#let bis(f, lo, hi) = { let (a, b) = (lo, hi); for i in range(60) { let c = (a + b) / 2; if f(a) * f(c) <= 0 { b = c } else { a = c } }; a }
#let RHO = bis(m => m * m * m - m - 1, 1, 2)
#let KAP = bis(m => m * m * m + m - 1, 0, 1)

#align(center, {
  text(size: 20pt, weight: "bold")[Constants of the tripod]
  v(0.2em)
  text(size: 12pt)[A supplement to _Triaxial arithmetic_]
  v(0.8em)
  text(size: 11pt)[The |Pleccation Hub community]
  v(0.1em)
  text(size: 9.5pt, fill: luma(90))[Edited by Leon, from work by Otoor and others \ December 2026]
})
#v(1em)
#block(inset: (x: 2.2em))[
  #set par(first-line-indent: 0em)
  #text(size: 10pt)[
    *Abstract.* The golden and plastic equations $x^2 = x cm +1$ and $x^3 = x cm +1$ on the tripod, and their analogues $x^N = x cm +1$ on $N$ rays, produce a family of algebraic constants. This supplement collects what is known about them: their degrees and Galois groups, which show that from five rays on they cannot be written with radicals; their relation to Pisot numbers; how often the equations are solvable modulo a prime; nested radicals, which on the tripod are defined for every starting value; closed forms for the plastic roots; and a table of every constant with its OEIS entry. Notation and results are those of _Triaxial arithmetic_, cited by section title.
  ]
]
#v(0.5em)
#outline(depth: 1, title: [Contents])

= Setting

We use the notation of _Triaxial arithmetic_: a number is $0$ or a pair $(sg, m)$ of a sign $sg in ZZ_N$ and a magnitude $m > 0$; combination $cm$ adds magnitudes of equal sign and otherwise lets the larger magnitude prevail, reduced by the smaller; fusion adds signs and multiplies magnitudes, so that $(sg, m)^k = (k sg, m^k)$. For $N = 3$ the signs are $+$, $-$, $|$.

The starting point is the following result of the section _Any number of rays_.

#proposition[On $N >= 2$ rays the equation $x^N = x cm +1$ has exactly one root on every ray: the magnitude $r > 1$ with $r^N = r + 1$ on the ray of $+$, and the magnitude $k < 1$ with $k^N = 1 - k$ on every other ray.] <prop-n-arms>

For $N = 2$ these are $phi$ and $1 slash phi$; for $N = 3$ they are the plastic number $rho approx #num(RHO)$ and $kappa approx #num(KAP)$.

#align(center, text(size: 0.9em, table(columns: 4, inset: 5pt, align: center,
  table.header([*rays* $N$], [*root on* $+$], [*root on the other rays*], [*remark*]),
  ..((2, [$phi$ and $abs(psi)$]), (3, [$rho$ and $kappa$]), (4, []), (5, [$1 slash rho$ on the other rays]), (9, [nine signs])).map(((n, name)) => (
    [$#n$], [$#num(bis(m => calc.pow(m, n) - m - 1, 1, 2), d: 6)$], [$#num(bis(m => calc.pow(m, n) + m - 1, 0, 1), d: 6)$], name)).flatten(),
)))

= The arithmetic of the roots on $N$ rays

The roots on the ray of $+$ are in the OEIS @oeis for $N = 3, 4, 5$ (A060006, A060007, A160155) and for $N = 6, dots, 10$ (A230159 to A230163), as is $kappa$ (A263719). The roots on the other rays for $N = 4$ and $5$, namely $0.724492$ and $0.754878$, are A356032 and A075778. The second is $1 slash rho$, the reciprocal of the plastic number, for a reason explained below. The roots on the other rays for $N = 6, dots, 10$, including $0.824301$ for $N = 9$, did not appear there in December 2026 (@table).

*Degrees.* The root on the ray of $+$ is a root of $x^N - x - 1$, which is irreducible over $QQ$ for every $N$ by a theorem of Selmer @selmer, so it is an algebraic number of degree exactly $N$. The root $k$ on the other rays is a root of $x^N + x - 1$. This polynomial is divisible by $x^2 - x + 1$, whose roots are the primitive sixth roots of unity, exactly when $N equiv 5$ modulo $6$: for such a root $zeta$ we have $zeta^N + zeta - 1 = 0$ if and only if $zeta^N = 1 - zeta = zeta^5$. Selmer's theorem shows that the remaining factor is irreducible, so $k$ has degree $N$, or $N - 2$ when $N equiv 5$ modulo $6$. For $N = 5$, the factorisation $x^5 + x - 1 = (x^2 - x + 1)(x^3 + x^2 - 1)$ shows that $k$ is a root of $x^3 + x^2 - 1$, and $(1 slash k)^3 = 1 slash k + 1$: the five-ray root is $1 slash rho$.

*Pisot numbers.* An algebraic integer greater than $1$ whose other conjugates all have absolute value less than $1$ is a _Pisot number_. The golden ratio and the plastic number are both Pisot, and the plastic number is the smallest Pisot number @siegel. For $N >= 4$ the root on the ray of $+$ is smaller than $rho$, since $r^N = r + 1$ forces $r$ to decrease as $N$ grows, so it is not a Pisot number. The two- and three-ray cases are therefore special in a second way. With nine signs, the golden and plastic equations have no roots on the new rays, because the signs cannot match; the equation $x^9 = x cm +1$ reaches all nine.

*Radicals, by way of primes.* The Galois groups of the signs are abelian (see the section _Symmetries of the tower of signs_ of _Triaxial arithmetic_). The Galois groups of the magnitudes produced by combination are, by contrast, as large as possible. The Galois group of a polynomial is the group of permutations of its roots that respect every algebraic relation among them. By Galois's theorem, the roots can be written with radicals, that is, built from whole numbers by $+$, $-$, $times$, $div$ and $n$-th roots, exactly when this group is _solvable_. The symmetric group $S_n$ of all permutations of $n$ roots is not solvable for $n >= 5$.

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

= Nested radicals <nested>

Over the reals, $phi = sqrt(1 + sqrt(1 + sqrt(1 + dots.c)))$ and $rho = root(3, 1 + root(3, 1 + dots.c))$: the constants are limits of the iteration $x_(n + 1) = (1 + x_n)^(1 slash k)$. On the reals this iteration needs $1 + x_n >= 0$ when $k$ is even. On the tripod every number has a unique square root, so the iteration is defined for every starting value, and the question is where it goes.

The square root on the tripod is $(sg, m)^(1 slash 2) = (2 sg, sqrt(m))$: squaring sends $(sg, m)$ to $(2 sg, m^2)$, and $2 dot 2 = 4 = 1$ in $ZZ_3$.

#proposition[For every $x_0$ in $T$, the sequence $x_(n + 1) = (+1 cm x_n)^(1 slash 2)$ reaches the ray of $+$ after finitely many steps and converges to $phi$.] <prop-golden-radical>

#proof[
  + If $x_n$ is $0$ or lies on the ray of $+$ with magnitude $m$, then $+1 cm x_n = +(1 + m)$, and $x_(n + 1) = +sqrt(1 + m)$ lies on the ray of $+$. So once the sequence is on the ray of $+$ it stays there.
  + On the ray of $+$ the magnitudes follow $m arrow.r.bar sqrt(1 + m)$. Its derivative $1 slash (2 sqrt(1 + m))$ is at most $1 slash 2$, so the map is a contraction of $[0, infinity)$, and the magnitudes converge to its fixed point, the positive root of $m^2 = m + 1$, which is $phi$.
  + Let $x_n = (sg, m)$ with $sg eq.not 0$. If $m < 1$, then $+1$ prevails, $+1 cm x_n = +(1 - m)$, and $x_(n + 1)$ lies on the ray of $+$.
  + If $m = 1$, then $+1 cm x_n = 0$ and $x_(n + 1) = 0$, so $x_(n + 2) = +1$.
  + If $m > 1$, then $x_n$ prevails, $+1 cm x_n = (sg, m - 1)$, and $x_(n + 1) = (2 sg, sqrt(m - 1))$, again off the ray of $+$.
  + While step 5 repeats, the magnitudes follow $m arrow.r.bar sqrt(m - 1)$, and $sqrt(m - 1) < m$ because $m^2 - m + 1 > 0$. So they decrease. If they stayed above $1$ forever, they would converge to some $L >= 1$ with $L^2 = L - 1$, which has no real solution.
  + So after finitely many steps step 3 or step 4 applies, the sequence reaches the ray of $+$, and by step 2 it converges to $phi$.
]

The constant $-1$ behaves differently. The equation $x^2 = x cm -1$ has the solution $|1 slash phi$, since $(|1 slash phi)^2 = -1 slash phi^2$ and $-1 cm |1 slash phi = -(1 - 1 slash phi) = -1 slash phi^2$, and this is a fixed point of $x arrow.r.bar (-1 cm x)^(1 slash 2)$. The iteration also has a cycle of length two.

#proposition[The map $x arrow.r.bar (-1 cm x)^(1 slash 2)$ exchanges $-a$ and $|b$, where $a approx 0.453398$ is the real root of $a^3 + 2 a - 1 = 0$ and $b = sqrt(1 + a) approx 1.205569$.] <prop-golden-minus>

#proof[
  + $-1 cm -a = -(1 + a)$, whose square root is $(2, sqrt(1 + a)) = |b$.
  + $b > 1$, so $-1 cm |b = |(b - 1)$, whose square root is $(4, sqrt(b - 1)) = (1, sqrt(b - 1))$, on the ray of $-$.
  + The cycle closes when $sqrt(b - 1) = a$, that is, $b = 1 + a^2$. With $b^2 = 1 + a$ this gives $(1 + a^2)^2 = 1 + a$, or $a (a^3 + 2 a - 1) = 0$.
  + The function $a^3 + 2 a - 1$ is increasing, with values $-1$ at $0$ and $2$ at $1$, so it has exactly one positive root, and it lies in $(0, 1)$.
]

In experiments with random starting values (`notes/constants/nested_radicals.py`) every orbit ended either at $|1 slash phi$ or on this cycle. The cycle comes from the square root itself: it exchanges the rays of $-$ and $|$. For roots of order $k$ prime to $3$ the same happens when $k equiv 2$ modulo $3$, while for $k equiv 1$ modulo $3$ the $k$-th root keeps every sign and only fixed points were observed. The fixed points are always the solutions of $x^k = x cm c$, counted in the corollary on the number of solutions in _Triaxial arithmetic_.

Cube roots are not unique: a number on the ray of $+$ has one cube root on each ray, and numbers on other rays have none. Choosing the root on the ray of $+$ at every step gives $rho$. Choosing the root on the ray of $-$ gives $-kappa$:

#proposition[Let $0 < m_0 < 1$ and $x_0 = -m_0$. The sequence $x_(n + 1) = -root(3, 1 - m_n)$, where $m_n$ is the magnitude of $x_n$, satisfies $x_(n + 1)^3 = +1 cm x_n$ and converges to $-kappa$. In other words, $kappa = root(3, 1 - root(3, 1 - root(3, 1 - dots.c)))$.] <prop-kappa-radical>

#proof[
  + Since $m_n < 1$, $+1 cm x_n = +(1 - m_n)$, which is $x_(n + 1)^3$; and $0 < root(3, 1 - m_n) < 1$, so every $m_n$ lies in $(0, 1)$.
  + The magnitudes follow $g(m) = root(3, 1 - m)$, which is decreasing, so $h = g compose g$ is increasing on $[0, 1]$.
  + $h(m) = m$ means $1 - root(3, 1 - m) = m^3$, that is, $1 - m = (1 - m^3)^3$. Now $(1 - m) - (1 - m^3)^3 = m (m - 1)(m^3 + m - 1)(m^4 + m^3 - 2 m - 1)$, and on $[0, 1]$ the last factor is at most $m + m - 2 m - 1 = -1$. So the fixed points of $h$ in $[0, 1]$ are $0$, $kappa$ and $1$.
  + Near $0$, $h(m) approx root(3, m slash 3) > m$, so $h(m) > m$ on $(0, kappa)$, since $h(m) - m$ has no zero there. At $m = 0.9$, $g(0.9) approx 0.464$ and $h(0.9) approx 0.812 < 0.9$, so likewise $h(m) < m$ on $(kappa, 1)$.
  + An increasing map with these properties moves every point of $(0, 1)$ monotonically towards $kappa$. So the even and the odd terms both converge to $kappa$.
]

The pair $0$, $-1$ is a cycle of the same map, since $+1 cm 0 = +1$ and $+1 cm -1 = 0$. It corresponds to the cycle $0, 1$ of $g$, and it repels.

= Closed forms of the plastic roots <closed-forms>

This appendix gives the radical expressions for $rho$, $kappa$ and the complex roots of $x^3 = x + 1$, and shows how the forms returned by a computer algebra system reduce to them. Throughout, put
$ a = root(3, 1/2 + sqrt(69)/18), quad b = root(3, 1/2 - sqrt(69)/18). $
Then $a^3 + b^3 = 1$ and $a b = root(3, 1/4 - 69/324) = root(3, 1/27) = 1/3$. (Note $sqrt(23 slash 108) = sqrt(69) slash 18$, so $a$ and $b$ are the two terms of Cardano's formula in the section _The plastic number_ of _Triaxial arithmetic_.)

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
  + The derivative $3 m^2 + 1$ is positive, so this is the only real root, and $kappa = c + d$. This is the formula of _Triaxial arithmetic_, since $sqrt(31 slash 108) = sqrt(93) slash 18$.
  + The product of the three roots of $m^3 + m - 1$ is $1$, so its complex roots have modulus $1 slash sqrt(kappa) approx 1.2106$. They play no role on the tripod.
]

= Table of constants <table>

The constants used in _Triaxial arithmetic_ and in this supplement, with their OEIS entries where they exist.

#align(center, text(size: 0.9em, table(columns: 3, inset: 4pt, align: (left, left, left),
  table.header([*constant*], [*value*], [*OEIS*]),
  [plastic number $rho$, $rho^3 = rho + 1$], [$1.3247179572$], [A060006],
  [$kappa$, $kappa^3 = 1 - kappa$], [$0.6823278038$], [A263719],
  [$1 slash kappa$, the supergolden ratio, $y^3 = y^2 + 1$], [$1.4655712319$], [not checked],
  [modulus $1 slash sqrt(rho)$ of the complex roots of $x^3 = x + 1$], [$0.8688369618$], [not checked],
  [threshold $a_* = 2 slash (3 sqrt(3))$ for $x^3 = x cm c$], [$0.3849001795$], [not checked],
  [$a$ with $a^3 + 2 a - 1 = 0$ (the $2$-cycle of @prop-golden-minus)], [$0.4533976515$], [not checked],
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

#bibliography("triaxial.bib", title: [References], style: "ieee")
