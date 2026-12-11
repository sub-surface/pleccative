// triaxial-paper.typ -- page style, theorem-like environments, Lean citations and parts, shared by
// triaxial.typ and its supplements. A supplement starts with
//   #import "lib/triaxial-paper.typ": *
//   #show: paper.with(title: "...")
// Lean daggers link to the index of formalised statements when the document has one (<lean-index>).
#import "triaxial-lib.typ": *



// ------------------------------------------------------------------------------------ Lean citations
// A statement checked in Lean carries a dagger, linked to the index of formalised statements (Appendix A).
// #leanfor(...) follows a theorem-like statement and marks it; #lean(...) marks the sentence it sits in.
#let dagger = context {
  let d = super(text(fill: luma(70), sym.dagger))
  if query(<lean-index>).len() > 0 { link(<lean-index>, d) } else { d }
}
#let lean(..names) = [#metadata((names: names.pos(), inline: true)) <leanmark>#dagger]
#let leanfor(..names) = [#metadata((names: names.pos(), inline: false)) <leanmark>]
#let pos-before(a, b) = a.page < b.page or (a.page == b.page and a.y < b.y)

// ---------------------------------------------------------------------- theorem-like environments
// One counter for theorems, lemmas, propositions, corollaries and definitions, numbered by section.
#let in-appendix = state("in-appendix", false)
#let thm-numbering(n) = context numbering(if in-appendix.get() { "A.1" } else { "1.1" }, counter(heading).get().first(), n)
#let formalised(fig) = {
  // the first #leanfor after this statement and before the next one marks it as checked in Lean
  let me = fig.location()
  let marks = query(selector(<leanmark>).after(me)).filter(m => not m.value.inline)
  if marks.len() == 0 { return false }
  let nxt = query(figure.where(kind: "thm").after(me)).filter(f => f.location() != me)
  nxt.len() == 0 or pos-before(marks.first().location().position(), nxt.first().location().position())
}
// A reference to a theorem-like figure: compute its number where the figure is, not where the reference is.
#let env(kind, body, name: none, upright: false) = figure(kind: "thm", supplement: kind, numbering: thm-numbering,
  caption: if name == none { none } else { name }, outlined: false,
  if upright { body } else { emph(body) })
#let theorem(name: none, body) = env([Theorem], body, name: name)
#let lemma(name: none, body) = env([Lemma], body, name: name)
#let proposition(name: none, body) = env([Proposition], body, name: name)
#let corollary(name: none, body) = env([Corollary], body, name: name)
#let conjecture(name: none, body) = env([Conjecture], body, name: name)
#let definition(name: none, body) = env([Definition], body, name: name, upright: true)
#let remark(body, name: none) = block(width: 100%, above: 1em, below: 1em)[_Remark#if name != none [ (#name)]._ #body]
#let example(body) = block(width: 100%, above: 0.9em, below: 0.9em)[_Example._ #body]
#let proof(body, of: none) = block(width: 100%, above: 0.8em, below: 1.1em,
  [_Proof#if of != none [ of #of]._ #body #h(1fr) $square$])
// one case of a proof, set off on its own line
#let case(title, body) = block(width: 100%, above: 0.75em, below: 0.75em, inset: (left: 1em), {
  set par(justify: false)
  [_#title._#h(0.45em)#body]
})
// open questions are numbered by section and can be referenced
#let question(body, name: none) = figure(kind: "question", supplement: [Question], outlined: false,
  numbering: n => context numbering("1.1", counter(heading).get().first(), n),
  caption: name, body)

#let part(num, title, blurb) = {
  pagebreak(weak: true)
  v(5em)
  align(center, block(width: 80%, {
    if num != "" { text(size: 10pt, fill: luma(120), tracking: 0.25em)[PART #num] }
    v(-0.1em)
    {
      show heading: set text(size: 20pt)
      heading(level: 1, numbering: none, outlined: true, bookmarked: true, supplement: [Part], title)
    }
    line(length: 25%, stroke: 0.6pt + luma(170))
    v(0.4em)
    text(size: 10.5pt, fill: luma(80), style: "italic", blurb)
  }))
  v(3em)
}
#let smash = $bar.o$   // assimilation
#let flatsum(..xs) = $[#xs.pos().join($,$)]$

// ---------------------------------------------------------------------------------------------- page
// The page style of the papers: use as  #show: paper.with(title: "...")
#let paper(title: "Triaxial arithmetic", body) = {
  set document(title: title, author: "The |Pleccation Hub community")
  set page(paper: "a4", margin: (x: 2.5cm, top: 2.6cm, bottom: 2.7cm), numbering: "1", number-align: center)
  set text(size: 11pt, lang: "en")
  set par(justify: true, leading: 0.64em, first-line-indent: 1.2em, spacing: 0.8em)
  set enum(indent: 1em, spacing: 0.9em)
  set list(indent: 1em, spacing: 0.8em)
  set heading(numbering: "1.1")
  set footnote.entry(separator: line(length: 25%, stroke: 0.5pt))
  set table(stroke: 0.5pt + luma(150))
  set math.equation(numbering: none)
  show figure.caption: set text(size: 0.9em)
  show figure: set block(breakable: false, above: 1.3em, below: 1.3em)
  show table: it => block(breakable: false, it)
  show heading: set block(above: 1.6em, below: 0.85em, sticky: true)
  show heading.where(level: 1): set text(size: 1.25em)
  show heading.where(level: 2): set text(size: 1.05em)
  show heading.where(level: 1): it => {
    counter(figure.where(kind: "thm")).update(0)
    counter(figure.where(kind: "question")).update(0)
    it
  }
  show link: set text(fill: rgb("#1F4FBF"))
  show ref: set text(fill: rgb("#1F4FBF"))
  show figure.where(kind: "thm"): it => block(width: 100%, above: 1.15em, below: 1.15em, breakable: false, align(left, {
    strong[#it.supplement #it.counter.display(thm-numbering)]
    if it.caption != none [ (#it.caption.body)]
    context if formalised(it) { dagger }
    strong[.]
    h(0.4em)
    it.body
  }))
  show ref: it => {
    let el = it.element
    if el != none and el.func() == figure and (el.kind == "thm" or el.kind == "question") {
      let loc = el.location()
      let sec = counter(heading).at(loc).first()
      let n = counter(figure.where(kind: el.kind)).at(loc).first()
      link(loc, [#el.supplement #numbering(if in-appendix.at(loc) { "A.1" } else { "1.1" }, sec, n)])
    } else { it }
  }
  show figure.where(kind: "question"): it => block(width: 100%, above: 1.1em, below: 1.1em, breakable: false, inset: (left: 1em), stroke: (left: 0.6pt + luma(150)), align(left, {
    strong[#it.supplement #it.counter.display(n => context numbering("1.1", counter(heading).get().first(), n))]
    if it.caption != none [ (#it.caption.body)]
    strong[.]
    h(0.4em)
    it.body
  }))
  show outline.entry.where(level: 1): it => if it.element.numbering == none and it.element.supplement == [Part] {
    v(0.6em); text(size: 0.8em, fill: luma(100), tracking: 0.12em, upper(it.element.body))
  } else { it }
  body
}
