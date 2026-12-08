// The whole deck on one page, for checking: typst compile games/deck/sheet.typ
#set page(width: auto, height: auto, margin: 10pt, fill: rgb("#e7e5e0"))
#let names = ("r", "g", "b").map(k => range(1, 14).map(n => (if n < 10 { "0" } else { "" }) + str(n) + k)).flatten() + ("joker-zero", "joker-bracket", "back")
#grid(columns: 13, gutter: 6pt, ..names.map(c => image("cards/" + c + ".svg", width: 1.25in)))
