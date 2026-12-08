// One card at full size, for checking: typst compile games/deck/one.typ --input c=13r
#set page(width: auto, height: auto, margin: 6pt, fill: rgb("#e7e5e0"))
#image("cards/" + sys.inputs.at("c", default: "13r") + ".svg", width: 2.5in)
