// The Prüfer 3-group ⟨g_n : g_(n+1)^3 = g_n, g_1^3 = e⟩ drawn on the tripod, after the Wikipedia picture of the
// Prüfer 2-group. The element g_n^k (3 ∤ k) is the sign k/3^n of a turn. e = +1 sits on the + ray, g_1 = −1 a third
// of a turn on, g_1^2 = |1, g_2 = η (a cube root of −1), g_2^2 = μ, and so on. Paper orientation: + at 30°, − at
// 150°, | at 270°. Colours run continuously red (+) → blue (−) → green (|).
// Compile: typst compile paper/figures/prufer3/prufer3.typ --ppi 200   (writes prufer3.png next to it)
#set page(width: 900pt, height: 900pt, margin: 0pt, fill: white)
#set text(font: ("New Computer Modern", "Libertinus Serif"))

#let N = 7                                    // levels drawn
#let LAB = 5                                  // levels labelled
#let R = 230                                  // circle radius (pt)
#let C = 450                                  // centre
#let COL = (rgb("#E5262D"), rgb("#1F5FFF"), rgb("#12A150"))   // +, −, |
#let hue(t) = {                               // t in [0, 1): a turn, coloured by the two nearest original signs
  let s = calc.rem(t * 3, 3)
  let q = calc.floor(s)
  let f = s - q
  color.mix((COL.at(q), (1 - f) * 100%), (COL.at(calc.rem(q + 1, 3)), f * 100%), space: oklab)
}
#let at(t, r) = {                             // the point at turn t and radius r, in page coordinates
  let a = 30deg + t * 360deg
  ((C + r * calc.cos(a)) * 1pt, (C - r * calc.sin(a)) * 1pt)
}
#let spoke(n) = 90 * calc.pow(0.62, n - 1)   // spoke length at level n
#let size(n) = 26 * calc.pow(0.66, n - 1)     // label size at level n
#let named = (                                // names on the original rays and for η, μ
  "1,0": [$e = +1$], "1,1": [$g_1 = -1$], "1,2": [$g_1^2 = |1$],
  "2,1": [$g_2 = eta$], "2,2": [$g_2^2 = mu$], "2,4": [$g_2^4 = -eta$], "2,5": [$g_2^5 = -mu$],
  "2,7": [$g_2^7 = |eta$], "2,8": [$g_2^8 = |mu$],
)

#place(top + left, dx: (C - R) * 1pt, dy: (C - R) * 1pt, circle(radius: R * 1pt, stroke: 1.4pt + luma(40)))
#for n in range(N, 0, step: -1) {
  let m = calc.pow(3, n)
  for k in range(m) {
    if n > 1 and calc.rem(k, 3) == 0 { continue }   // drawn at a lower level
    if n == 1 and k == 0 { }                        // e is drawn with level 1
    let t = k / m
    let L = spoke(n)
    place(top + left, line(start: at(t, R), end: at(t, R + L), stroke: (0.3 + 1.6 * calc.pow(0.6, n - 1)) * 1pt + hue(t)))
    if n <= LAB {
      let key = str(n) + "," + str(k)
      let lab = if key in named { named.at(key) } else if k == 1 { $g_#n$ } else { $g_#n^#k$ }
      let wide = calc.abs(calc.cos(30deg + t * 360deg)) * (if n == 1 { 60 } else if n == 2 { 42 } else { size(n) * 0.8 })
      let p = at(t, R + L + size(n) * 0.9 + (if n == 1 { 22 } else if n == 2 { 10 } else { 0 }) + wide)
      place(top + left, dx: p.at(0) - 80pt, dy: p.at(1) - 0.6 * size(n) * 1pt,
        box(width: 160pt, align(center, text(size: size(n) * 1pt, fill: hue(t).darken(15%), lab))))
    }
  }
}
#place(top + left, dx: 0pt, dy: (C - 34) * 1pt, box(width: 900pt, align(center, text(size: 20pt, fill: luma(60))[$ZZ(3^infinity)$])))
#place(top + left, dx: 0pt, dy: (C + 2) * 1pt, box(width: 900pt, align(center, text(size: 11pt, fill: luma(90))[
  $chevron.l g_n : g_(n+1)^3 = g_n, space g_1^3 = e chevron.r$ \ the sign $g_n^k$ is $k slash 3^n$ of a turn])))
