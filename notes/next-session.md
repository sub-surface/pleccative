# Next session: correct the paper and the foundations companion

Written 2026-12-04, after the two cheat sheets (`paper/cheatsheet-plane.pdf`, `paper/cheatsheet-arms.pdf`)
and the GIF (`paper/figs/pleccative-geometry.gif`, from `code/anim_geometry.py`). The sheets are now ahead
of `paper/pleccative.tex` (v3) and `paper/foundations.tex`. Bring both documents in line, roughly in this order.

## 1. Two systems: the plane and the arms (biggest change)
- The community's "different arms cancel, the larger one wins" (`+5 ◎ |7 = |2`) is exactly our `add360`
  (`oplus` in `lean/Arms.lean`). Adopt their symbol `◎` (TeX `\circledcirc`, macro `\oc` in `cs-style.tex`)
  and keep `add360` as the Lean name.
- Present two named systems:
  - **plane** (ℤ[ω]), where you compute;
  - **arms** (`◎`), what you see.
- They are linked by **snap**: subtract the middle amount and keep what sticks out.
  The key identity is `x ◎ y = snap(x + y)`, so "the arms are the plane snapped after every step".
- Arms scorecard, with the Lean names:
  - commutative (`oplus_comm`)
  - 0 is the identity (`oplus_zero`)
  - same arm adds (`oplus_same_arm`)
  - × distributes (`oplus_distrib`)
  - NOT associative (`oplus_not_assoc`)
  - two opposites (`two_inverses`)
- Worked example to include: add +5, |7 and |²3.
  - The three orders give |²1, +1 and |5.
  - The plane gives ⟨5,7,3⟩, which snaps to |2.
- Include the chevron picture of the snap map (level sets are V's whose sides run parallel to the honest-negative rays).
- Remember the earlier one-dimensional results (± line plus a pleccative ray). They are a *different* arms model;
  keep them clearly separate from `◎`.

## 2. Why |² and not a negative arm (foundations)
- The paper already says this. The foundations note only asserts it. Add the one-line reason:
  the sign of −1 must undo itself, so it is a half turn; then arms come in pairs, so there are never three
  (`no_three_signs`).
- Also note that blue *is* "minus (red + green)" additively, |²1 = −(1 + |1), but not multiplicatively.

## 3. Multiplication = adding turned copies
- ⟨2,1,0⟩ × x = x + x + (|1·x). Use the worked example ⟨2,1,0⟩ × ⟨3,1,0⟩ = ⟨5,4,0⟩, with N = 21.
- State the one genuinely new rule versus ℤ: in ℤ multiplication is forced by addition, but here you also need
  |1·|1 = |²1 (that is, ω² + ω + 1 = 0), like i² = −1.

## 4. Powers (new section in both documents)
- Rules: x^(m+n) = xᵐxⁿ, (xᵐ)ⁿ = x^(mn), (xy)ⁿ = xⁿyⁿ, and N(xⁿ) = N(x)ⁿ.
  These are now `pow_add_rule`, `pow_mul_rule`, `mul_pow_rule` and `norm_pow` in `lean/Plane.lean` §11.
- Geometry: stretch n times and turn n times. (|2)² = |²4 and (|2)³ = +8.
  Units have period 6; |1 has period 3; −1 has period 2.
- Precedence: bars bind like minus, so 9|5² = 9 + |25, but (9|5)² = ⟨56,65,0⟩, of size 61² (checked in Lean).
- Negative powers live in the fractions: x⁻¹ = x̄/N(x).
- Roots are not unique (three cube roots of 1).
- Pleccative exponents such as 2^|1 need logarithms and are multivalued, like iⁱ. Say so; don't define them.

## 5. Euler
- |1 = e^{2πi/3} and 1 + |1 = e^{iπ/3} (the "sixth turn").
- e^{iπ} = |1 + |²1, and i√3 = |1 − |²1 = √−3 = ⟨1,2,0⟩.
- 1 + |1 + |²1 = 0 is "e^{iπ} + 1 = 0 in thirds".
- Lean has checked:
  - (1+ω)² = ω
  - (1+ω)³ = −1
  - (1+ω)⁶ = 1
  - (ω − ω²)² = −3
- **Orientation caveat:** the drawing puts green *clockwise* from red. With the usual anticlockwise i, that means
  |1 = e^{−2πi/3}. The mirror swaps |1 with |²1, just as conjugation swaps i with −i, so either choice is fine.
  Say this once.

## 5b. Powers, roots and exponents on the arms (now on the arms sheet; prove in Arms.lean)
- Roots of |^k r: the size is r^(1/n), and the turn j must satisfy jn = k (mod 3). If 3 does not divide n, there is exactly
  one root (sqrt(|4) = |^2 2; sqrt(+4) = +2 only). If 3 divides n, there are three roots or none (cbrt(+8) = +2, |2, |^2 2;
  cbrt(|8) does not exist).
- No exponential on the arms: if E(x (o) y) = E(x)E(y) into any group, E is constant. The two opposites of +1
  force E(|1) = E(|^2 1) = E(+1)^-1, so every value squares to 1, and E(+t) = E(+t/2)^2 = 1. Lean this using
  oplus_same_arm and a scaled two_inverses.
- In the plane, 2^|1 = e^(|1 ln 2) has size 1/sqrt 2 and is turned about 34 degrees: it lies off every arm and is multivalued.

## 5c. Framing: signs are turns (the "kin" table, now on both character sheets)
- Put this table in the paper's introduction and in foundations §1:

  | sign | turn | Euler      | builds | directions |
  |------|------|------------|--------|------------|
  | −    | ½    | e^{iπ}     | ℤ      | 2          |
  | \|   | ⅓    | e^{2πi/3}  | ℤ[ω]   | 6 (3 arms + 3 honest negatives) |
  | i    | ¼    | e^{iπ/2}   | ℤ[i]   | 4          |

- The bar is minus's sibling, not a new i: (|1)² = |²1. Only a quarter turn squares to −1. In ℤ[ω], −1 is not a
  square (the units square to 1, |1, |²1), but −3 = (|1 − |²1)² is.
- The plane is canonical; the arms are a display (snap after each step). Don't merge with i into ℤ[ζ₁₂]: that ring
  is dense in the plane, so the lattice picture is lost.
- What the arms can't hold: −1, i, an exponential, associativity, unique opposites, and Euclid. Of Euler, only
  |³ = 1 survives.
- The sheets are now portrait "character sheets": class, home, alignment, stats, abilities, weaknesses, kin,
  spellbook and proof scroll. Mirror the abilities/weaknesses lists in the paper's summary box.

## 6. Smaller fixes
- Adopt the bar-as-operator convention everywhere (paper notation section, canon, PINNED):
  9|5 = 9 + |5 = ⟨9,5,0⟩; multiplication always gets ×.
- Division with remainder: nearest-point rounding gives N(r) ≤ ⅓N(y) (the hexagon picture). Lean proves the
  easier ¾ bound by rounding each coordinate; say both, and optionally prove the ⅓ bound.
- Still open from before:
  - add the Lake project files (lakefile, lean-toolchain);
  - put the three one-dimensional results into Lean;
  - README next steps.
- Site: add the cheat sheets and the GIF to `site/scripts/sync.mjs` and a nav link. Deploying still needs Leon's OK.

## Files the corrections touch
`paper/pleccative.tex`, `paper/foundations.tex`, `canon/CANON.md`, `canon/PINNED.md`, `README.md`,
`lean/lean-output.txt`, `site/scripts/sync.mjs`.

## 7. Community stipulations (Dec 2026 "starting point" draft) and our answers
- Their system is exactly the Arms. Their arms are +, |, −. Their − is NOT our |² (Leon, 2026-12-04): −r sits at the
  Plane point |²r, but in ◎ it is an opposite of +r (like minus) while in × it is ⅔ of a turn (like |²). No Plane number
  does both (|²1 doesn't cancel 1; honest −1 = ⟨0,1,1⟩ squares to 1). In the papers: never write "− = |²"; write the
  placement map ι(−r) = |²r, × commutes with ι, ◎ = snap∘(ι+ι). Arms sheet fixed accordingly.
  Stipulations 1–3 are one sign per number, same-sign addition, and the tug of war. All of it is checked in
  `code/arms_check.py` and laid out on `paper/cheatsheet-arms.pdf` page 2.
- A (subtraction): define x − y as the z with y + z = x. Then |2 − |1 = |1 is unique, but |1 − |2 ∈ {+1, −1}.
  In general there are one or two answers.
- B (associative combination): impossible as a binary operation. Their 0 identity plus +1 cancelling both −1
  and |1 forces |1 = −1. The fix is an n-ary rule: total each sign, subtract the smallest total, then tug
  (= snap of the Plane sum).
- C (multiplication): sizes multiply and turns add, so − × − = |. That price is forced (`bar_absorbing`).
- DONE in Lean (Arms.lean §5): tug, line_add (two arms = the real line), assoc_two_arms, solvable, no_assoc_combination (B), no_additive_cover (no additive snap), no_exponential. Still open in Lean: "at most two solutions" (only checked) and roots. Related work: Aliaga-Rojas et al., The Multisign Algebra, arXiv:2512.05421 (tug of war = their s=3 case; they prove the s-1 inverses, nothing on n-ary/snap).

## 8. Added 2026-12-04 (late): material for the rewrite
- Sign multiplication is forced: three signs with + as 1 and every sign undoable form a group of order 3,
  so turns add (Z/3). The only freedom is naming. Leppy's community table agrees. Lean it (easy).
- Subtraction: "x ◎ (−1·y)" (Leppy) picks one of the two answers by handedness (the |1 rule picks the
  other; each arm gets picked equally often, so it is not a positive bias). It fails to undo ◎ in 147/484
  pairs (always when x is on + and y on −; 1 − (−1) = 0).
- Why two answers: in the Plane, |1 − |2 = −|1, the half-turn point exactly between + and −; the arms can
  only offer its two neighbours.
- Community diagram (add in the plane, slide parallel to the uninvolved arm) is now on arms sheet p1.
- Prior art to cite: Aliaga-Rojas et al. arXiv:2512.05421 (tug of war, s signs); PolySign numbers
  (T. Golden, sci.math; H. von Eitzen), whose P3 looks like our Plane: check before claiming the Plane.

## 9. Community context (read from the Discord, 2026-12-04)
- ℤ[ω] was proposed on the server independently (Jimmy, James Pagán: Euclidean domain, ι(−1)=ω²; Olivia Maxwell's ⟨a,b,c⟩ pulls;
  forsnel "Z[w] with no ordering"; angerberry). wibbuffey argues it is not Z[w] (continuity objection). CooCoo333: "vector addition
  then project back" = snap. Credit them in the motivation for the Plane.
- Multiplication: consensus table (Leppy, wilkal) = cyclic; Kali's exhaustive search found 3 assoc+comm+cancellative tables.
  Rival tables still floating (matthew: − × − = −).
- Server rule 5 + gvmii/pleccatives README: no AI-written theories/proofs/docs/tools. Strong anti-AI sentiment. Leon to decide
  how/whether to share; anything posted there must be disclosed as AI-assisted.
- Community resources: github.com/gvmii/pleccatives (mdbook, nearly empty), an Overleaf, VC meetings 8pm UTC.

## 10. Done 2026-12-04 (late) + the rewrite outline
- New: paper/primer.tex ("Start here", 2 pp: Arms basics slowly + Try-it; primes on Arms vs Plane; code/primer_figs.py),
  paper/mandelbrot.tex (1 p; code/mandel_plec.py). Arms Mandelbrot (z×z)◎c: + ray c ≤ 1/4; | and − rays
  c ≤ ¼√(9+6√3) ≈ 1.1009 (256r⁴−288r²−27=0; 2-cycle between | and − saddle-node). snap(z²+c) on the plane = unbounded
  bands (half-turn c snaps to 0). Mirror (tricorn) spikes point along the honest negatives.
- Leon 2026-12-04: the server is fine with AI if the work is good, readable, not slop. Naming people for credit is OK.
- REWRITE OUTLINE (pleccative.tex v4):
  1 Intro: the third sign; the community; two systems; what we prove.
  2 The Arms (community's, their notation +,|,−): stipulations, ◎, forced sign table, scorecard w/ Lean names, A–C answers,
    impossibility (no_assoc_combination, no_additive_cover, no_exponential), arms primes = ordinary primes, Arms Mandelbrot.
  3 Bridge: snap; ι(−r) = |²r (placement, NOT equality); × commutes with ι; ◎ = snap∘(ι+ι); credit CooCoo333, Olivia Maxwell,
    James Pagán, Jimmy, forsnel; address wibbuffey's "not Z[w]/continuity" objection.
  4 The Plane = ℤ[ω]: arithmetic, turned copies, powers, Euler, division (⅓ vs ¾), primes (split/inert/ramified), colour race, GRH.
  5 Why the Plane: each Arms loss recovered; what the Arms keep (one sign, display).
  6 Prior art: Eisenstein; PolySign (Golden, sci.math; von Eitzen); Multisign (arXiv:2512.05421); Baker–Jin hyperfields.
  Foundations: same split, short; axioms + Lean index.

## 11. Site facelift + Worker backend (2026-12-04, DEPLOYED, version 94065b7d)
- Style now matches the PDFs: self-hosted TeX Gyre Pagella (site/public/fonts, subset woff2), sheet header (eyebrow, italic
  title, rule) via Base props eyebrow/heading/aside, white shadowed cards, small-caps eyebrows (.eyebrow, .f for formulas).
- New pages: /arms (interactive tug of war, undo with all answers, ×, fair total, scorecard, A–C), /mandelbrot (zoom video
  + 5 panels), /library (all PDFs). Home rewritten around Arms vs Plane with community credits.
- Worker: site/worker/index.js (wrangler.toml main, ASSETS binding, run_worker_first): security + cache headers, JSON API
  /api/arms (combine|undo|multiply|total) and /api/plane (add|sub|mul|div|norm|factor). Tested locally with wrangler dev.
- sync.mjs copies 7 PDFs + figs (mandel-*.png, zoom-quartic.mp4, zoom-poster.jpg, og.png).
- Zoom: code/mandel_zoom.py (numba, 2x2 SS); target 0.49858394090584074+0.0057281696935338i, w 3.2 -> 1.5e-5, 420 frames.
- Deploy: `npx wrangler deploy` from Pleccative numbers/. Leon authorised deploys on 2026-12-04.

## 12. Exponents (2026-12-04)
- paper/exponents.tex: now a 10-page tufte paper "Pleccative Powers" (abstract, 10 sections, 3 figures, Lean appendix, refs);
  ledger code/exponents_check.py (E1-E22, all ok). Old card version superseded (Desktop pleccative-powers.pdf is the old one).
  Extra results: exponential_values_are_signs (36 Plane exponentials), sqrt2 not in Q(w), (P)+(T) force 2^z=e^{z ln2}, mirror rule,
  |1^|1 = -e^{-pi/sqrt3}|1, |1-tower diverges (repelling fixed pt, |mult|=1.033), 3-adic 4^|1 open question.
  Lean file + lean/Exponent.lean (namespace PlecExp, compiles,
  standard axioms): only_units/no_two_pow (Plane powers only for signs), sqrt_neg_three, I_from_plane (i=(|1-|²1)/√3),
  complex_eq_real_plane (ℂ = ℝ + ℝ|1), three_arms, two_pow_arms, norm_two_pow_w (|2^|1|²=1/2), circulant, cubic_pythagoras.
- 2^|1 ≈ 0.5835+0.3994i, size 1/√2, 34.4° from + towards |. Functions of order 3 are classical (Muldoon–Ungar 1996).
- Candidate section for the paper rewrite: "why exponents force ℂ".

## 13. v4 book written (2026-12-04): paper/pleccative.pdf, 62 pp
- Master `paper/pleccative.tex` (tufte-book + `plec-style.tex`), chapters in `paper/v4/` (titlepage, preface, ch01–ch13, appA glossary, appB Lean index + ledger (chapters B, C), appD number theory, refs). v3 archived in `paper/archive/`.
- New Lean: Arms.sign_table_forced, Arms.no_idempotent_sign, Plec.neg_one_not_square (in lean-output.txt). `python code/lean_refs.py` checks all 170 \lean citations (0 missing). Ledgers: `code/v4_check.py` (V1–V12), `exponents_check.py` (E1–E22), all ok.
- Figures: `code/figures_v4.py` → paper/figs/v4/ (newton, colour-z*, arms-race, zoom-strip); primes-big.jpg is a 1600px copy of figs/primes-big.png.
- Open FOR REVIEW marks (4): wibbuffey paraphrase (ch06); named infinity proposals (ch08); colour-race novelty (ch10); PolySign/von Eitzen comparison + refs (ch12).
- Known gaps: 62 pages (target ~30; Leon OK with longer for diagrams); primer not restyled; site not yet synced to v4 PDF.
- Tufte gotcha: any \caption on a figure/figure* goes to the margin; marginfigures near a figure* collide. Use uncaptioned \begin{center} blocks there. Never nest \Lean (a margin note) inside \sidenote: "Float(s) lost".

## 14. QA pass + site v2 (2026-12-04, DEPLOYED, version 914c90e1)
- Book: review fixes across ch01–ch13 + appA (norm/size terminology, proofs tightened, try-its + `\gem` margin notes + `\plecmini` mascot); 65 pp, 0 errors; `code/lean_refs.py` = 170 citations, 0 missing. angerberry added to Plane credits (ch06, ch13, primer, site).
- Primer: book pointer, "Words to know", "Where next" (mascot `\plecmascot`), "Three small gems".
- Site: dark mode (toggle + `t`, remembered; AMOLED black, ANSI-style RGB — Leon asked for "ANSII/amoled RGB rather than brown"; light theme neutral greys). Canvases are recoloured in dark mode by a fillStyle/strokeStyle remap in Base.astro (greys flip lightness, hues kept); inline SVGs use an invert filter. Also: prev/next pager (`[` `]`), `?` shortcuts dialog, back-to-top, heading anchors, skip link, print CSS, reduced motion. New /gallery (lightbox, 14 book figures, synced by scripts/sync.mjs), library lists the book + exponents.pdf, home has random "gem" card + book card.
- Deploy gotcha: kill any `astro preview` first (it locks a native .node file and `npm ci` fails with EPERM). Preview locally with `python -m http.server` in site/dist and Playwright at 127.0.0.1 (not localhost).
- Still open: Leon's review of the 4 FOR REVIEW marks (ch06 wibbuffey paraphrase, ch08 infinity naming, ch10 colour-race novelty, ch12 PolySign/von Eitzen).
- Visual pass (later, version 818082c7): `\flabel` now prints chapter-numbered refs (was "Figure 2" for 10.2, book-wide); `\Lean` notes ragged-right; fixed overlaps on p25 (table col), p29/30 (norm marginfigure, now offset [1.4cm] next to "Which norms occur?"), p45 (sidenote offset [2.9cm] under Fig 10.2 caption), p52 (Fig 12.2 offset [2.6cm]); App B ragged; refs running head. fig_race recoloured red ("red's lead"), labels boxed. Tufte rule: \marginnote (\Lean, \gem) does NOT avoid floats; sidenotes/marginfigures stack but can be pushed off-page; use the [offset] argument and re-render.

## §15 Playground + Arms × (2026-12-04, deployed)
- Site: /play is a full-screen sandbox (Arms/Plane toggle; expression language in `site/src/scripts/playmath.js`: ◎ + − × ÷ ^ √ ∛ fair mirror norm snap factor inv, recipes ⟨a,b,c⟩, fractions; drag literal operands, click lattice to insert, pan/zoom/pinch, z² powers overlay, snap zones, URL-hash state, history, keys / m p z g n 0). /calculator and /turns redirect there (astro.config redirects); /arms is now the reading page "Arms & Plane" (scorecard + new × section). `arms.js` is unused now. Engine tests: scratchpad testplay.mjs (37 cases, rebuild if needed).
- Lean: Arms.lean §7 (mul: comm/assoc/inverse/distributes both sides, retract_mul, sqrt_unique, cube_roots, mirror) and §8 (oplus_pt, at_most_two, no_undo, leppy_fails, fair/mul_fair, no_ordered_tug); Plane.recipe_mul/recipe_add. Axioms in lean-output.txt.
- Book 67 pp: ch04 §4.4 "Multiplication on its own", ch05 no_undo para + §5.3 "Which is bigger?", scorecard rows, appB lists; lean_refs 230 citations, 0 missing.
- Primer restyled to the site look (white, hairlines, RGB E5262D/12A150/1F5FFF), new "Surprises, proved in Lean" card, primes "Try it".
- Decided (Leon: "follow the spirit of the community"): Arms mode now REJECTS stacked signs (−|5, +|5) and signs on brackets/functions (−(|5), |√4) with the community's "one sign each" message, plus a one-click fix rewriting it as a product (−1 × |5 = +5). |²5 is still accepted on the Arms as −5 (same ray, one glyph), with a note. Plane mode is unchanged: −|5 is honest minus times |5.
- Multiplication rule, as explained to Leon: Arms number = (ray, size), turns + = 0, | = 1, − = 2 thirds; x × y has size = product, ray = turns added mod 3; 0 absorbs. Recipes: ⟨p,q,r⟩ × ⟨s,t,u⟩ = ⟨ps+qu+rt, pt+qs+ru, pu+qt+rs⟩ (colour indices add mod 3), same formula on both systems (Plane.recipe_mul).
- Nothing pending on the Pleccative thread; next step is whatever Leon brings back from the server.

## §16 Reorganisation + Arms notation pass (2026-12-05)
- Repo reorganised (commit e97f815): paper/book (was v4), paper/archive/{v1,v2,v3}, hackenbush/{film,research},
  code/data, notes/; READMEs per folder; CONTRIBUTING, LICENSE (MIT code, CC BY 4.0 writing), community/ (index of
  community docs, OPEN-PROBLEMS), .github issue templates. site/public copies are generated by sync.mjs, git-ignored.
  Community PDFs are NOT in the repo (Leon: keep them out for now). Leon is making the GitHub repo public.
- Notation (Leon): the Arms/axial system uses −, never |². |² is Plane-only. Done in canon (v4 rewrite of CANON.md and
  PINNED.md), Lean comments (Arms.lean recompiled, standard axioms), arms_check.py, playground (Arms mode now refuses
  |²5 with a one-click fix to −5).
- "fair total" renamed "flat sum" everywhere (community name); playground accepts [a, b, c] (and flat(…)).
- Book (69 pp): ch04 flat-sum convention (Olivia Maxwell, kurbusmax), Mirabelle's theorem, new §"How far can brackets
  move a sum?" (bracket gap: distance is EXACTLY the smallest size, proved; arms_check §7); ch05 §"What dimension are
  the Arms?"; ch06 triples-doc remark + §"An exponential after all" (E(z) = snap(e^{ιz}), zeros 2π(2m+1)/(3√3);
  arms_check §8); ch11 Mandelbrot credit to Olivia; ch13 credits.
- Next: foundations.tex rewrite (step 5); Lean: bracket gap, flat exponential (open problems 1–2). Leon has questions
  about injectivity.

## §17 Triaxial documents (2026-12-07)
- Otoor's annotated review became `triaxial.typ` (axes) + `planar.typ` (plane sketch); helpers `triaxial-lib.typ`;
  the review is frozen at `paper/archive/otoors-annotated.typ`. Lean: `lean/OtoorsTypst.lean` (162 decls), checked
  both ways by `tools/otoors_cert.py` (part of `check.py`).
- Credits: Otoor (draft), Ellie (tripod geometry, forced theorems), BravoReturns (η/μ), k + Vandell (assimilation),
  Leon (tables; Leon is also "Hugh Chungus" on the server: credit as Leon).
- Figures: `tools/sign_tables.py` → `figures/tables/` (power tables 3–243, GIF, copies, roots; tiling.typ).
- Open (Lean): Ellie's non-expansiveness and uniqueness theorems; her bracket rule and one-root-per-arm for any number
  of arms (needs ANum generalised over the sign group). Leon previews Typst in VS Code (Tinymist).
