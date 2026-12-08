// Identities, inverses and functions on the axes and in the Plane.
// A working document for the community voice chats. Every claim marked [I1] … [I14] is checked by
// code/identities_check.py; Lean names refer to lean/Axial.lean and lean/Plane.lean.
// Notation follows community/pinned.md: on the axes the rays are +, |, − (never |²).

#set document(title: "Identities, inverses and functions")
#set page(paper: "a4", margin: 2.2cm, numbering: "1")
#set text(size: 11pt)
#set par(justify: true)
#set heading(numbering: "1.")
#set enum(indent: 1em)

// the community's macros (from the voice-chat draft)
#let op = $compose$
#let rm = $times.o$
#let ra = $plus.o$
#let anti = $minus.o$
#let iden(x) = $epsilon_#x$

#let box-of(kind, title, body) = block(
  width: 100%, inset: 8pt, radius: 3pt, stroke: 0.5pt + luma(170),
  [*#kind* #if title != none [(#title)]. #body],
)
#let thm(title: none, body) = box-of("Theorem", title, body)
#let defn(title: none, body) = box-of("Definition", title, body)
#let pf(body) = block(inset: (left: 1em), [_Proof._ #body #h(1fr) $square$])
#let check(tag) = text(size: 8pt, fill: luma(110), [\[#tag\]])

#align(center)[
  #text(size: 17pt)[*Identities, inverses and functions*] \
  #text(size: 11pt)[on the axes and in the Plane] \
  #v(2pt)
  #text(size: 9pt)[Community working notes · Pleccative server voice chats, December 2026 · written up with Claude]
]

#v(6pt)

= Symbols

#table(
  columns: (auto, 1fr),
  stroke: none,
  inset: 4pt,
  [$+r, |r, -r$], [axial numbers: size $r$ on the red, green or blue ray. On the axes, $-$ is a ray, not minus.],
  [$a ra b$], [combination (the tug of war, also written ◎ or $+$): same ray adds, different rays pull and the bigger wins by the difference.],
  [$[a, b, c]$], [the flat sum: total each ray, subtract the middle total.],
  [$a rm b$], [multiplication: sizes multiply, turns add ($+ = 0$, $| = 1/3$, $- = 2/3$ of a turn).],
  [$a op b$], [any operation, in general statements.],
  [$iden(op)$], [the identity of $op$: $a op iden(op) = iden(op) op a = a$.],
  [$b anti a$], [anticombination: the *set* of all $x$ with $a ra x = b$.],
  [$"inv" a$], [the inverses of $a$: $"inv" a = iden(ra) anti a$.],
  [$"mirror"(x)$], [swap the green and blue rays.],
  [$chevron.l a, b, c chevron.r$], [a Plane number: $a$ steps along $+$, $b$ along $|$, $c$ along $|^2$.],
  [$iota$, snap], [placement (axial $->$ Plane, $iota(-r) = |^2 r$) and snap (Plane $->$ axial).],
)

= Identities

#defn(title: "identity")[An element $iden(op)$ with $a op iden(op) = iden(op) op a = a$ for every $a$.]

#thm(title: "an identity is unique")[If $e$ and $e'$ are both identities for $op$, then $e = e'$.]
#pf[$e = e op e' = e'$: the first step uses that $e'$ is an identity, the second that $e$ is. No brackets are moved, so this holds on the axes too.]

So $iden(ra) = 0$ and $iden(rm) = +1$, and nothing else works #check("I1").

= Inverses

#defn(title: "inverse")[$b$ is an inverse of $a$ for $op$ when $a op b = b op a = iden(op)$.]

#thm(title: "inverses are unique when brackets don't matter")[If $op$ is associative and $b$, $c$ are both inverses of $a$, then $b = c$.]
#pf[$b = b op (a op c) = (b op a) op c = c$. The middle step moves brackets.]

On the axes this fails, and that is the whole story of the tug of war:
$ +1 ra |1 = 0 quad "and" quad +1 ra -1 = 0. $
So $+1$ has *two* inverses, and by the theorem $ra$ cannot be associative (`two_inverses`, `oplus_not_assoc`). In general the inverses of a number of size $r$ are the two numbers of size $r$ on the other two rays #check("I3"). Under $rm$ every nonzero axial number has exactly one inverse: $(|r)^(-1) = -(1 slash r)$ (`mul_inv_arms`, `inv_unique`).

*Notation warning.* Writing $f^(-1)(a)$ for "the inverse of $a$" assumes there is exactly one. On the axes, under $ra$, write it as a set.

= Anticombination

#defn(title: "anticombination")[$b anti a := {x : a ra x = b}$: everything that turns $a$ into $b$. Read it "$b$ minus $a$", target first, like subtraction. Then $"inv" a = 0 anti a$.]

#thm(title: "the anticombination table")[For $a$ of size $r > 0$ on ray $s$ #check("I2"):
#table(
  columns: (auto, auto),
  inset: 5pt,
  [*target $b$*], [*$b anti a$*],
  [$0$], [the other two rays, size $r$ (two answers)],
  [on a different ray from $a$], [$b$'s ray, size $|b| + r$ (one answer)],
  [on $a$'s ray, size $> r$], [$a$'s ray, size $|b| - r$ (one answer)],
  [on $a$'s ray, size $= r$], [${0}$],
  [on $a$'s ray, size $< r$], [both other rays, size $r - |b|$ (two answers)],
)
So $b anti a$ always has one or two elements, never none and never three (`solvable`, `at_most_two`).]

Examples: $0 anti (+1) = {|1, -1}$, #h(0.5em) $(+2) anti (+9) = {-7, |7}$, #h(0.5em) $(|5) anti (+4) = {|9}$.

*Properties.*
+ $a ra x = b$ for every $x in b anti a$ (that is the definition), and $a in (a ra b) anti b$, sometimes with a second element.
+ Multiplying and mirroring pass through: $c rm (b anti a) = (c rm b) anti (c rm a)$ for $c != 0$, and $"mirror"(b anti a) = "mirror" b anti "mirror" a$ #check("I9").
+ $"inv"("inv" a)$ is all three numbers of $a$'s size, $a$ included #check("I3").

#thm(title: "anticombination is not a function")[No rule $s(dot, dot)$ satisfies $s(x ra y, y) = x$ for all axial numbers (`no_undo`).]
#pf[$s(0, |1)$ would have to be both $+1$ (from $+1 ra |1 = 0$) and $-1$ (from $-1 ra |1 = 0$).]

= Negation

We can still _choose_ one inverse for each number. $n(x) = (-1) rm x$ works: it sends $+1 |-> -1$, $|1 |-> +1$, $-1 |-> |1$, and $x ra n(x) = 0$ always. So does $(|1) rm x$ #check("I4"). But:

#thm(title: "negation never undoes itself")[There is no map $n$ with $x ra n(x) = 0$ and $n(n(x)) = x$ for every $x$ #check("I5") (`no_involutive_negation`).]
#pf[$n$ sends each of $+r, |r, -r$ to one of the other two (an inverse has the same size, on another ray, because $x ra x = 2x != 0$). If $n(n(x)) = x$, then $n$ pairs these three numbers off two by two, and three things cannot be paired off.]

With $n(x) = (-1) rm x$ we get $n(n(x)) = (|1) rm x$: the _other_ inverse. Negation has order three, not two. This is the shortest reason the axial system's $-$ is not minus, and why Lepanem's subtraction $x ra n(y)$ fails to undo $ra$ in 147 of 484 cases (`leppy_fails`).

= Which laws hold?

#thm(title: "two variables: everything")[Every law in two variables that holds for $+$ on the ordinary number line also holds for $ra$ #check("I7").]
#pf[Any two axial numbers lie on a common line made of two rays, the line is closed under $ra$, and on it $ra$ is ordinary addition (`line_add`). So any expression in $x$ and $y$ is computed exactly as on the number line.]

So $ra$ is commutative, *power-associative* ($x ra (x ra x) = (x ra x) ra x$), *alternative* ($(x ra x) ra y = x ra (x ra y)$) and *flexible*. The first failures need three variables: associativity fails at $(+1, |1, -1)$, and the medial law $(x ra y) ra (z ra w) = (x ra z) ra (y ra w)$ fails too #check("I8"). Brackets only matter when all three rays are involved (`assoc_two_arms`), and then they move the answer by exactly the smallest size (the bracket gap, book ch. 4).

= Injectivity

A map is _one-to-one_ (injective) if different inputs give different outputs, and _onto_ (surjective) if every output is reached.

#table(
  columns: (auto, auto, auto, 1fr),
  inset: 5pt,
  [*map*], [*one-to-one*], [*onto*], [*why*],
  [$x |-> a ra x$ (axial, $a != 0$)], [no], [yes], [$+1 ra |1 = +1 ra -1$; at most two inputs per output #check("I6")],
  [$x |-> a + x$ (Plane)], [yes], [yes], [undone by subtracting $a$],
  [$x |-> c rm x$ ($c != 0$)], [yes], [yes#super[\*]], [undone by $c^(-1)$],
  [$x |-> x^2$ (axial)], [yes], [yes], [square roots are unique: $sqrt(-4) = |2$ (`sqrt_unique`)],
  [$x |-> x^3$ (axial)], [no], [no], [$+2, |2, -2$ all cube to $+8$; nothing cubes to $|8$ #check("I12")],
  [placement $iota$], [yes], [no], [respects $rm$, not $ra$],
  [snap], [no], [yes], [$chevron.l 5,3,0 chevron.r$ and $chevron.l 2,0,0 chevron.r$ both snap to $+2$; snap$(iota(x)) = x$ #check("I14")],
)
#text(size: 9pt)[#super[\*] On the axes; in the Plane's integers only for the six units, and in its fractions always.]

The first row is the root of everything in §4: you cannot cancel. $a ra x = a ra y$ does not give $x = y$.

= Functions that respect the operations

#defn[$f$ _respects_ $ra$ if $f(x ra y) = f(x) ra f(y)$ for all $x, y$; likewise for $rm$.]

Multiplying by a fixed $c$ respects $ra$ (`mul_oplus`), and so does mirror (`mirror_oplus`). These are all of them:

#thm(title: "the maps that respect combination")[If $f$ respects $ra$ on the axes with rational sizes, then $f = 0$, or $f(x) = c rm x$, or $f(x) = c rm "mirror"(x)$, where $c = f(+1)$. With real sizes the same holds if $f$ is continuous #check("I10").]
#pf[
+ $f(0) = f(0 ra 0) = f(0) ra f(0) = 2 f(0)$, so $f(0) = 0$.
+ On one ray: $f(+(n t)) = f(+((n-1) t)) ra f(+t)$, and a number combined with itself stays on its ray, so by induction $f(+(n t)) = n f(+t)$. Taking $t = 1 slash q$ gives $f(+t) = t f(+1)$ for every rational $t > 0$. The same holds on the other rays.
+ $f(+1) ra f(|1) = f(+1 ra |1) = f(0) = 0$, and likewise for the other two pairs. So the three values $f(+1), f(|1), f(-1)$ cancel in pairs: either all are $0$ (then $f = 0$), or they have one size $k$ and lie on three different rays.
+ So $f$ permutes the rays and scales by $k$. A permutation of three rays is a turn, or a turn after a mirror, so $f$ agrees with $c rm x$ or $c rm "mirror"(x)$ on all three rays, and by step 2 everywhere.
For real sizes, step 2 needs continuity, exactly as for $f(x + y) = f(x) + f(y)$ on the number line.
]

#thm(title: "the symmetries of the axial system")[The maps that respect both $ra$ and $rm$ (and are not $0$) are the identity and mirror #check("I11").]
#pf[With $f(x) = c rm x$: $f(x rm y) = c rm x rm y$ must equal $f(x) rm f(y) = c rm c rm x rm y$, so $c = c rm c$ and $c = +1$. The same with mirror.]

#thm(title: "the symmetries of the Plane")[The ring symmetries of the Plane $ZZ[omega]$ are the identity and mirror #check("I13").]
#pf[A ring symmetry fixes $1$, so it fixes every whole number, and it is decided by where $omega = |1$ goes. That image must still satisfy $u^2 + u + 1 = 0$, whose only solutions are $|1$ and $|^2 1$.]

So *the axial system and the Plane have the same symmetries*: leave everything alone, or swap green and blue.

= In the language of algebra

#table(
  columns: (auto, 1fr),
  inset: 5pt,
  [*structure*], [*what it is*],
  [(axial, $ra$)], [a commutative *unital magma*: identity $0$; power-associative and alternative, not associative; every equation $a ra x = b$ has one or two solutions, so it is _not_ a quasigroup (that needs exactly one)],
  [(axial without $0$, $rm$)], [a commutative *group*: (sizes) $times$ (three turns)],
  [axial, both], [$rm$ distributes over $ra$ on both sides (`mul_oplus`, `oplus_mul`) and over flat sums (`mul_fair`)],
  [Plane $ZZ[omega]$], [a *ring* with unique factorisation; its fractions $QQ(omega)$ form a *field*],
)

= Open questions

+ *Lean.* Formalise §7 (the maps respecting $ra$). (§5 is done: `no_involutive_negation`.)
+ *Flat sums.* Which maps respect the flat sum, $f([x_1, ..., x_n]) = [f(x_1), ..., f(x_n)]$? Is it the same list?
+ *Wild maps.* Without continuity, are there maps respecting $ra$ that are not on the list (as with $f(x+y) = f(x)+f(y)$ on $RR$)?
+ *Functions of one variable.* Which polynomials $[a_n x^n, ..., a_0]$ are one-to-one on the axes? (Odd powers that are not multiples of 3 behave like $x^2$.)
+ *Anticombination as an operation on sets.* Extending $ra$ to sets, $A ra B = {a ra b}$, makes $anti$ an honest operation. What laws does it satisfy? This is where the axial system meet hyperfields.

#v(6pt)
#text(size: 9pt)[Checks: `python code/identities_check.py` (I1–I16). Credits: Leon and the voice chat for the questions; Olivia Maxwell (Table 4.2, flat sums), kurbusmax (operations write-up), Lepanem (the negation rule). Released under CC BY 4.0.]
