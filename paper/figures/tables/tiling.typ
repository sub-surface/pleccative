// tiling.typ -- "adding the 81-sign power table to itself three times gives the 27-sign table, tiled".
// Compile:  typst compile paper/figures/tables/tiling.typ paper/figures/tables/tiling.png --ppi 200
// The pictures are drawn by tools/sign_tables.py.

#set page(width: auto, height: auto, margin: 10pt, fill: white)
#set text(size: 9pt)

#let pic(name, w) = image(name, width: w, scaling: "pixelated")
#let cap(body) = text(size: 7.5pt, fill: luma(80), body)
#let op(s) = text(size: 16pt, s)
#let W = 72pt

// the 27-sign table, drawn nine times, with the seams marked
#let tiled = box(width: W, height: W, {
  for i in range(3) { for j in range(3) {
    place(top + left, dx: j * W / 3, dy: i * W / 3, pic("power-27.png", W / 3))
  } }
  for k in (1, 2) {
    place(top + left, dx: k * W / 3, line(length: W, angle: 90deg, stroke: 0.8pt + white))
    place(top + left, dy: k * W / 3, line(length: W, stroke: 0.8pt + white))
  }
})

#let item(body, lab) = stack(spacing: 4pt, body, cap(lab))

#grid(columns: 9, column-gutter: 5pt, align: center + horizon,
  item(pic("power-81.png", W), [$E$, 81 signs]), op[$+$],
  item(pic("power-81.png", W), [$E$]), op[$+$],
  item(pic("power-81.png", W), [$E$]), op[$=$],
  item(pic("power-81-times-3.png", W), [$3E$: sign of $a^(3n)$]), op[$=$],
  item(tiled, [$E$, 27 signs, tiled $3 times 3$]),
)
#v(4pt)
#align(center, text(size: 8pt)[$3 n a$ turns out of $81$ is $n a$ turns out of $27$: three copies of the table forget all but a third of the signs, and repeat.])
