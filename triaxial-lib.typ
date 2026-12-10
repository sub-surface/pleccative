// triaxial-lib.typ -- shared symbols, colours, tables and drawing helpers for triaxial.typ and planar.typ.
// Conventions: signs + = 0, − = 1, | = 2 (thirds of a turn).  In every table the COLUMN is a, the ROW is b.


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
#let labelled(lab, body) = align(center, stack(spacing: 6pt, body, text(size: 0.85em, lab)))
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
#let aside(body) = block(fill: luma(243), inset: 12pt, radius: 3pt, width: 100%, text(size: 0.95em, body))
#let theorem(name, body) = block(stroke: (left: 2.5pt + luma(140)), inset: (left: 12pt, y: 5pt), width: 100%)[*#name.* #body]
#let proof(body) = block(inset: (left: 12pt), text(size: 0.95em)[_Proof._ #body])
#let example(body) = block(stroke: 0.6pt + luma(190), inset: 10pt, radius: 3pt, width: 100%)[#text(fill: luma(90))[*Example.*] #body]
#let num(x, d: 4) = str(calc.round(x, digits: d))
#let callout(label, col, body) = block(width: 100%, inset: (left: 12pt, rest: 10pt), stroke: (left: 3pt + col),
  fill: col.lighten(93%), radius: (right: 3pt), text(size: 0.92em)[#text(fill: col.darken(25%), weight: "bold", label) #h(0.2em) #body])
#let works(body) = callout("✓ Works.", rgb("#12A150"), body)
#let fix(body) = callout("✗ Needs fixing.", rgb("#D9822B"), body)
#let proposal(body) = callout("◇ Proposal.", rgb("#1F5FFF"), body)
#let openq(body) = callout("? Open question.", rgb("#8E44AD"), body)
#let gotcha(body) = callout("⚠ A common mistake.", rgb("#C0392B"), body)
// A Lean citation. tools/triaxial_cert.py checks every name here exists in lean/Triaxial.lean.
#let lean(..names) = box(inset: (x: 4pt, y: 2pt), radius: 2pt, fill: rgb("#E9F5EC"),
  text(size: 0.68em, fill: rgb("#2E6B3A"))[✓ Lean: #names.pos().map(n => raw(n)).join(", ")])

// ---------------------------------------------------------------------------- pictures
// Rays: + at 30°, − at 150°, | at 270° (each sign a third of a turn further round).
#let ANG = (30deg, 150deg, 270deg)
#let armxy(k, r) = (r * calc.cos(ANG.at(k)), r * calc.sin(ANG.at(k)))
// The three rays, with dots at whole sizes; `pts` are (xy, label, colour); `segs` are (xy, xy, stroke).
#let doodle(size: 220, unit: 22, reach: 4, pts: (), segs: (), rings: ()) = {
  // The box is sized from the drawing itself, so rays, sign labels and point labels never leave it.
  // `size` is kept for old calls and ignored.
  let R = (reach + 0.4) * unit                       // length of each ray
  let lab = 22                                       // room for the sign at the end of each ray
  let extra = pts.fold(0, (m, p) => calc.max(m, calc.sqrt(calc.pow(p.at(0).at(0), 2) + calc.pow(p.at(0).at(1), 2)) * unit - R))
  let Rx = calc.max(R, R + extra)
  let hw = Rx * calc.cos(30deg) + lab + 34            // half width: ray, sign label, point labels on the right
  let up = Rx * 0.5 + lab + 6
  let bot = Rx + 10
  for r in rings { bot = calc.max(bot, r * unit + 4); up = calc.max(up, r * unit + 4) }
  let P(p) = ((hw + p.at(0) * unit) * 1pt, (up - p.at(1) * unit) * 1pt)
  box(width: 2 * hw * 1pt, height: (up + bot) * 1pt, {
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
      if k != 2 {
        let q = P(armxy(k, reach + 0.4 + 14 / unit))
        place(top + left, dx: q.at(0) - 5pt, dy: q.at(1) - 10pt, text(fill: COL.at(k), size: 14pt, signs.at(k)))
      } else {
        let q = P(armxy(k, reach + 0.4))
        place(top + left, dx: q.at(0) + 6pt, dy: q.at(1) - 12pt, text(fill: COL.at(k), size: 14pt, signs.at(k)))
      }
    }
    for sg in segs { place(top + left, line(start: P(sg.at(0)), end: P(sg.at(1)), stroke: sg.at(2))) }
    for pt in pts {
      let q = P(pt.at(0))
      place(top + left, dx: q.at(0) - 3.5pt, dy: q.at(1) - 3.5pt, circle(radius: 3.5pt, fill: pt.at(2)))
      let off = if pt.len() > 3 { pt.at(3) } else { (6, -7) }   // optional label offset (dx, dy) in pt
      place(top + left, dx: q.at(0) + off.at(0) * 1pt, dy: q.at(1) + off.at(1) * 1pt, text(size: 11pt, fill: pt.at(2), pt.at(1)))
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

// constants and walks on the axes (Section on the famous constants)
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

// A table equation, drawn like Leon's sketches: tables and symbols in a row, captions under tables.
// items: (body, caption) pairs for tables, or plain content for symbols such as [$+$] or [$=$].
#let teq(..items) = align(center, grid(columns: items.pos().len(), column-gutter: 0.55em, align: center + horizon,
  ..items.pos().map(it => if type(it) == array { labelled(text(size: 11pt, it.at(1)), it.at(0)) } else { text(size: 22pt, it) })))
// a 3x3 sign table shown with numbers 0, 1, 2 (Leon's style), coloured by sign
#let ntab(f, cs: 24pt) = grid3(f, cell: numcell, cs: cs)

// The fold: the plane R^3 / (1, 1, 1), with the point t = (t_+, t_-, t_|) drawn at t_+ + t_- w + t_| w^2,
// is folded onto the tripod by F(t) = (ray of the largest coordinate, largest - second largest).
// Each ray owns the 120-degree sector around it; the level sets of F are chevrons parallel to the sector walls.
// `sums`: list of (summands as ((k, m), ...), label of the result) drawn as vector sum + fold.
#let fold-figure(unit: 13.0, reach: 8.0, sums: ()) = {
  let R = reach * unit
  let S = 2 * R + 40
  let c = S / 2
  let dirv(a) = (calc.cos(a), calc.sin(a))
  let P(x, y) = ((c + x * unit) * 1pt, (c - y * unit) * 1pt)
  let clipr = reach                                   // keep everything inside the disc of radius reach
  box(width: S * 1pt, height: S * 1pt, {
    for k in range(3) {
      let a = ANG.at(k)
      let (lo, hi) = (a - 60deg, a + 60deg)
      // sector fill: fan of thin triangles approximating the disc sector
      let pts = ((c * 1pt, c * 1pt),) + range(13).map(i => { let t = lo + (hi - lo) * i / 12; P(clipr * calc.cos(t), clipr * calc.sin(t)) })
      place(top + left, polygon(fill: COL.at(k).lighten(88%), stroke: none, ..pts))
      // chevrons: level m, arms parallel to the two walls, going outwards
      for m in range(1, int(reach)) {
        let v = dirv(a)
        for w in (lo, hi) {
          let d = dirv(w)
          // walk from m*v along d until leaving the disc
          let s = 0.0
          let (px, py) = (m * v.at(0), m * v.at(1))
          // solve |p + s d| = clipr
          let b = px * d.at(0) + py * d.at(1)
          let cc = px * px + py * py - clipr * clipr
          let s1 = -b + calc.sqrt(b * b - cc)
          place(top + left, line(start: P(px, py), end: P(px + s1 * d.at(0), py + s1 * d.at(1)), stroke: 0.5pt + COL.at(k).lighten(45%)))
        }
      }
      // the ray, and the wall (opposite ray) dashed
      let v = dirv(a)
      place(top + left, line(start: P(0, 0), end: P(clipr * v.at(0), clipr * v.at(1)), stroke: 1.8pt + COL.at(k)))
      place(top + left, line(start: P(0, 0), end: P(-clipr * v.at(0), -clipr * v.at(1)), stroke: (paint: luma(110), thickness: 0.7pt, dash: "dashed")))
      let q = P((clipr + 1.0) * v.at(0), (clipr + 1.0) * v.at(1))
      place(top + left, dx: q.at(0) - 6pt, dy: q.at(1) - 9pt, text(fill: COL.at(k), size: 13pt, signs.at(k)))
    }
    for (terms, lab, off) in sums {
      let (x, y) = (0.0, 0.0)
      let path = ((0.0, 0.0),)
      for (k, m) in terms {
        let v = dirv(ANG.at(k))
        x += m * v.at(0); y += m * v.at(1)
        path.push((x, y))
      }
      for i in range(path.len() - 1) {
        let (a, b) = (path.at(i), path.at(i + 1))
        place(top + left, line(start: P(..a), end: P(..b), stroke: 1.1pt + black))
      }
      // fold: ray of largest total, largest - second
      let T = (0.0, 0.0, 0.0)
      for (k, m) in terms { T.at(k) += m }
      let order = range(3).sorted(key: i => -T.at(i))
      let (wk, mag) = (order.at(0), T.at(order.at(0)) - T.at(order.at(1)))
      let v = dirv(ANG.at(wk))
      place(top + left, line(start: P(x, y), end: P(mag * v.at(0), mag * v.at(1)), stroke: (paint: black, thickness: 1.1pt, dash: "densely-dotted")))
      let q = P(x, y)
      place(top + left, dx: q.at(0) - 2.8pt, dy: q.at(1) - 2.8pt, circle(radius: 2.8pt, fill: white, stroke: 1pt + black))
      let r = P(mag * v.at(0), mag * v.at(1))
      place(top + left, dx: r.at(0) - 3.4pt, dy: r.at(1) - 3.4pt, circle(radius: 3.4pt, fill: COL.at(wk)))
      place(top + left, dx: r.at(0) + off.at(0) * 1pt, dy: r.at(1) + off.at(1) * 1pt, box(fill: white, inset: 1pt, text(size: 9.5pt, fill: COL.at(wk), lab)))
    }
    place(top + left, dx: c * 1pt - 2.5pt, dy: c * 1pt - 2.5pt, circle(radius: 2.5pt, fill: black))
  })
}

// A lattice drawn as dots with its unit vectors: `basis` = two vectors (x, y), `units` = list of (vector, colour).
#let lattice-figure(basis, units: (), size: 150.0, unit: 22.0, title: []) = {
  let c = size / 2
  let P(x, y) = ((c + x * unit) * 1pt, (c - y * unit) * 1pt)
  let (b1, b2) = basis
  box(width: size * 1pt, height: (size + 16) * 1pt, {
    for i in range(-8, 9) { for j in range(-8, 9) {
      let (x, y) = (i * b1.at(0) + j * b2.at(0), i * b1.at(1) + j * b2.at(1))
      if x * x + y * y <= calc.pow(c / unit - 0.3, 2) {
        let q = P(x, y)
        place(top + left, dx: q.at(0) - 2.2pt, dy: q.at(1) - 2.2pt, circle(radius: 2.2pt, fill: luma(120)))
      }
    } }
    for (v, col) in units {
      place(top + left, line(start: P(0, 0), end: P(v.at(0), v.at(1)), stroke: 1.6pt + col))
      let q = P(v.at(0), v.at(1))
      place(top + left, dx: q.at(0) - 3pt, dy: q.at(1) - 3pt, circle(radius: 3pt, fill: col))
    }
    place(top + left, dx: 0pt, dy: size * 1pt, box(width: size * 1pt, align(center, text(size: 9pt, title))))
  })
}
