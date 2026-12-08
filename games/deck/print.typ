// Print the deck at real size (2.5 x 3.5 in), nine cards to an A4 page, with thin cut marks.
//   typst compile games/deck/print.typ        -> print.pdf (fronts; add the back page if you print duplex)
#set page(paper: "a4", margin: (x: 12mm, y: 14mm))
#let names = ("r", "g", "b").map(k => range(1, 14).map(n => (if n < 10 { "0" } else { "" }) + str(n) + k)).flatten() + ("joker-zero", "joker-bracket")
#let card(c) = box(stroke: 0.2pt + luma(200), image("cards/" + c + ".svg", width: 2.5in, height: 3.5in))
#for i in range(0, names.len(), step: 9) {
  align(center, grid(columns: 3, gutter: 0pt, ..names.slice(i, calc.min(i + 9, names.len())).map(card)))
  pagebreak(weak: true)
}
#align(center, grid(columns: 3, gutter: 0pt, ..range(9).map(_ => card("back"))))
