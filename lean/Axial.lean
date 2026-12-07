/-
  Axial.lean -- the arms system: every number on one of three arms, combined with ◎ (Lean name `oplus`;
  earlier `add360`).  The blue arm is written `−`, as the community does; `|²` is Plane notation only.
  ==========================================================================================

  Checked against Mathlib (rev 0df444a).  No `sorry`, no new axioms.

  §1  Sign systems: wishes W1 (closed rays), W2 (single-valued), W5 (signs multiply by a group).
  §2  The no-go theorem: the sign of the honest −1 (of a ring) is a central involution, so the number of signs is even.
      In particular three signs whose arms are closed and multiply like turns are impossible
      in any ring: the arms can never carry the whole of school algebra.
  §3  The three-sign monoid lemma: if (−)·(−) = +, associativity makes | absorbing.
  §4  ◎: combine on the tripod by adding recipes and subtracting the median colour,
      i.e. x ◎ y = snap(x + y).  Commutative, 0 is neutral, same arm adds, multiplication
      distributes; NOT associative, and +1 has two opposites.
  §5  What the arms can and cannot do: tug of war, two arms = the real line, every equation
      solvable, no associative cover, no exponential.
  §6  The sign table is forced.
  §7  Multiplying on the arms: sizes multiply, turns add.  × is commutative and associative, +1
      is "times one", no zero divisors, every nonzero number has exactly one inverse (the nonzero
      axial numbers are a commutative group under ×), × distributes over ◎ on both sides and
      commutes with snapping.  Every axial number has exactly ONE square root; there is no
      honest minus (only +1 squares to +1); every cube lies on the + arm, so | and − numbers have
      no cube roots while each +r has three.  The mirror (swap | and −) respects ◎ and ×.
  §8  Undoing: at most two answers to a ◎ z = b; no rule can undo the tug of war; Leppy's rule
      fails; no order respects ◎; the flat sum is symmetric and × distributes over it.

  The plane system ℤ[ω] (where every law holds) is in Plane.lean.
  Companion to the arms cheat sheet and the paper's Parts I-II.
-/
import Mathlib

namespace Axial

/-! ## §1  Sign systems -/

/-- A **sign system** on a ring `R` with sign group `S`.
* `sign` is a function on the units, so every nonzero number has exactly one sign (W2);
* it is a group homomorphism, so signs multiply by the group law of `S` (W5);
* `closed`: two numbers of the same sign add to a nonzero number of that sign (W1, closed rays). -/
structure SignSystem (R : Type*) [Ring R] (S : Type*) [Group S] where
  sign : Rˣ →* S
  surj : Function.Surjective sign
  closed : ∀ x y : Rˣ, sign x = sign y → ∃ z : Rˣ, (z : R) = x + y ∧ sign z = sign x

variable {R : Type*} [Ring R] {S : Type*} [Group S]

/-! ## §2  The no-go theorem -/

/-- The sign of `−1` is not `+`: otherwise `1` and `−1` would share a ray, and their sum `0`
would have to be a unit. -/
theorem sign_neg_one_ne_one [Nontrivial R] (T : SignSystem R S) : T.sign (-1) ≠ 1 := by
  intro h
  obtain ⟨z, hz, -⟩ := T.closed 1 (-1) (by rw [h, map_one])
  have : (z : R) = 0 := by rw [hz]; simp
  exact z.ne_zero this

/-- `(−1)² = 1`, so the sign of `−1` squares to `+`. -/
theorem sign_neg_one_sq (T : SignSystem R S) : T.sign (-1) ^ 2 = 1 := by
  rw [← map_pow]; simp

/-- **The sign of −1 is an involution**: an element of order exactly two. -/
theorem orderOf_sign_neg_one [Nontrivial R] (T : SignSystem R S) :
    orderOf (T.sign (-1)) = 2 :=
  orderOf_eq_prime (sign_neg_one_sq T) (sign_neg_one_ne_one T)

/-- **It is central**: `−1` commutes with everything, and `sign` is onto. -/
theorem sign_neg_one_central (T : SignSystem R S) (s : S) : Commute (T.sign (-1)) s := by
  obtain ⟨x, rfl⟩ := T.surj s
  show T.sign (-1) * T.sign x = T.sign x * T.sign (-1)
  rw [← map_mul, ← map_mul, neg_one_mul, mul_neg_one]

/-- **No-go theorem.** A finite sign group has an even number of signs. -/
theorem card_even [Nontrivial R] [Finite S] (T : SignSystem R S) : Even (Nat.card S) := by
  have h := orderOf_dvd_natCard (T.sign (-1))
  rw [orderOf_sign_neg_one T] at h
  exact even_iff_two_dvd.mpr h

/-- **Corollary (the headline).** No ring carries three signs satisfying W1, W2, W4, W5. -/
theorem no_three_signs [Nontrivial R] [Finite S] (T : SignSystem R S) : Nat.card S ≠ 3 := by
  intro h3
  have := card_even T
  rw [h3] at this
  exact absurd this (by decide)

/-- The ordinary signs of `ℚ` form a sign system with sign group `ℤˣ = {±1}`:
the axioms are not vacuous. -/
def ratSigns : SignSystem ℚ ℤˣ where
  sign :=
    { toFun := fun x => if (x : ℚ) < 0 then -1 else 1
      map_one' := by simp
      map_mul' := by
        intro x y
        have hx := x.ne_zero; have hy := y.ne_zero
        simp only [Units.val_mul]
        rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
        · rw [if_neg (not_lt.mpr (mul_pos_of_neg_of_neg h1 h2).le), if_pos h1, if_pos h2]; simp
        · rw [if_pos (mul_neg_of_neg_of_pos h1 h2), if_pos h1, if_neg (not_lt.mpr h2.le)]; simp
        · rw [if_pos (mul_neg_of_pos_of_neg h1 h2), if_neg (not_lt.mpr h1.le), if_pos h2]; simp
        · rw [if_neg (not_lt.mpr (mul_pos h1 h2).le), if_neg (not_lt.mpr h1.le),
            if_neg (not_lt.mpr h2.le)]; simp }
  surj := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  closed := by
    intro x y hxy
    have hx := x.ne_zero; have hy := y.ne_zero
    simp only [MonoidHom.coe_mk, OneHom.coe_mk] at hxy ⊢
    rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
    · have hs : (x : ℚ) + y < 0 := by linarith
      exact ⟨Units.mk0 _ hs.ne, rfl, by rw [Units.val_mk0, if_pos hs, if_pos h1]⟩
    · rw [if_pos h1, if_neg (not_lt.mpr h2.le)] at hxy; exact absurd hxy (by decide)
    · rw [if_neg (not_lt.mpr h1.le), if_pos h2] at hxy; exact absurd hxy (by decide)
    · have hs : 0 < (x : ℚ) + y := by linarith
      exact ⟨Units.mk0 _ hs.ne', rfl,
        by rw [Units.val_mk0, if_neg (not_lt.mpr hs.le), if_neg (not_lt.mpr h1.le)]⟩

/-! ## §3  The monoid lemma

Drop addition and look only at how three signs `+ = 1`, `|`, `−` multiply.
If the multiplication is associative and `(−)·(−) = +` (the rule the thread first wanted),
then `|` swallows everything: it cannot be a sign of the same kind as the other two. -/

theorem bar_absorbing {M : Type*} [Monoid M] (p n : M) (hp1 : p ≠ 1) (hn1 : n ≠ 1) (hpn : p ≠ n)
    (hall : ∀ x : M, x = 1 ∨ x = p ∨ x = n) (hnn : n * n = 1) :
    p * n = p ∧ p * p = p := by
  have key : p * n = p := by
    rcases hall (p * n) with h | h | h
    · exact absurd (calc p = p * (n * n) := by rw [hnn, mul_one]
        _ = (p * n) * n := (mul_assoc _ _ _).symm
        _ = n := by rw [h, one_mul]) hpn
    · exact h
    · exact absurd (calc p = p * (n * n) := by rw [hnn, mul_one]
        _ = (p * n) * n := (mul_assoc _ _ _).symm
        _ = n * n := by rw [h]
        _ = 1 := hnn) hp1
  refine ⟨key, ?_⟩
  rcases hall (p * p) with h | h | h
  · exact absurd (calc n = (p * p) * n := by rw [h, one_mul]
      _ = p * (p * n) := mul_assoc _ _ _
      _ = p * p := by rw [key]
      _ = 1 := h) hn1
  · exact h
  · exact absurd (calc n = p * p := h.symm
      _ = p * (p * n) := by rw [key]
      _ = (p * p) * n := (mul_assoc _ _ _).symm
      _ = n * n := by rw [h]
      _ = 1 := hnn) hn1

/-! ## §4  ◎ (the tug of war; Lean name `oplus`)

A tripod point is a colour vector `v : Fin 3 → ℝ` with at most one nonzero entry, which is
positive. Addition adds colour vectors and then *retracts*: subtract the median entry and keep
what stays positive. On each of the three lines `+/|`, `|/−`, `−/+` this is ordinary addition. -/

/-- The median of three reals. -/
noncomputable def med (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

/-- The retraction to the tripod. -/
noncomputable def retract (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => max (v i - med (v 0) (v 1) (v 2)) 0

/-- ◎: `x ◎ y = retract (x + y)`, i.e. snap of the Plane sum. -/
noncomputable def oplus (x y : Fin 3 → ℝ) : Fin 3 → ℝ := retract (x + y)

/-- The point `r` on arm `i`. -/
noncomputable def pt (i : Fin 3) (r : ℝ) : Fin 3 → ℝ := Pi.single i r

/-- Same arm: amounts add. -/
theorem oplus_same_arm (i : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    oplus (pt i r) (pt i s) = pt i (r + s) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [oplus, retract, med, pt, hr, hs, add_nonneg]

/-- Two different arms: the larger amount wins and the smaller cancels against it,
e.g. `+4 ◎ −5 = −1`. -/
example : oplus (pt 0 4) (pt 2 5) = pt 2 1 := by
  funext j; fin_cases j <;> simp [oplus, retract, med, pt, Fin.ext_iff] <;> norm_num

/-- **◎ is not associative**: `(+1 ◎ −1) ◎ |1 = |1` but `+1 ◎ (−1 ◎ |1) = +1`.
(The arms are indexed `+ = 0`, `| = 1`, `− = 2`.) -/
theorem oplus_not_assoc :
    oplus (oplus (pt 0 1) (pt 2 1)) (pt 1 1) ≠ oplus (pt 0 1) (oplus (pt 2 1) (pt 1 1)) := by
  intro h
  have := congrFun h 1
  simp [oplus, retract, med, pt, Fin.ext_iff] at this

/-- ◎ is commutative. -/
theorem oplus_comm (x y : Fin 3 → ℝ) : oplus x y = oplus y x := by
  simp [oplus, add_comm]

/-- `0` changes nothing. -/
theorem oplus_zero (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) : oplus (pt i r) 0 = pt i r := by
  funext j; fin_cases i <;> fin_cases j <;> simp [oplus, retract, med, pt, hr]

/-- **Two opposites.** `+1` cancels against both `|1` and `−1`.  In ordinary arithmetic an
opposite is unique *because* brackets don't matter, so this is the root of `oplus_not_assoc`. -/
theorem two_inverses : oplus (pt 0 1) (pt 1 1) = 0 ∧ oplus (pt 0 1) (pt 2 1) = 0 := by
  constructor <;> (funext j; fin_cases j <;> simp [oplus, retract, med, pt, Fin.ext_iff])

/-! ### Multiplication distributes over ◎

Multiplying a tripod number by `|r` (or `+r`, `−r`) does two things: it scales every amount by
`r ≥ 0` and it turns the arms.  Both commute with the retraction, so `z(x ◎ y) = zx ◎ zy`. -/

/-- The median does not care which of the three amounts comes first. -/
theorem med_rotate (a b c : ℝ) : med b c a = med a b c := by
  simp only [med, max_def, min_def]
  split_ifs <;> linarith

theorem med_scale {c : ℝ} (hc : 0 ≤ c) (a b d : ℝ) : med (c * a) (c * b) (c * d) = c * med a b d := by
  simp only [med]
  rw [mul_max_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc,
    mul_max_of_nonneg _ _ hc]

/-- Scaling every amount by `c ≥ 0` commutes with the retraction. -/
theorem retract_scale {c : ℝ} (hc : 0 ≤ c) (v : Fin 3 → ℝ) : retract (c • v) = c • retract v := by
  funext i
  simp only [retract, Pi.smul_apply, smul_eq_mul, med_scale hc]
  rw [← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Turning by a third: arm `+` goes to `|`, `|` to `−`, `−` to `+`. -/
def turn (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => v (i - 1)

theorem retract_turn (v : Fin 3 → ℝ) : retract (turn v) = turn (retract v) := by
  funext i
  have e : med (turn v 0) (turn v 1) (turn v 2) = med (v 0) (v 1) (v 2) := by
    simp only [turn]
    rw [show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide,
      show (2 : Fin 3) - 1 = 1 by decide]
    exact (med_rotate _ _ _).symm
  simp only [retract, e]
  rfl

theorem oplus_scale {c : ℝ} (hc : 0 ≤ c) (x y : Fin 3 → ℝ) :
    oplus (c • x) (c • y) = c • oplus x y := by
  simp only [oplus, ← smul_add, retract_scale hc]

theorem oplus_turn (x y : Fin 3 → ℝ) : oplus (turn x) (turn y) = turn (oplus x y) := by
  simp only [oplus]
  rw [← retract_turn]
  rfl

/-- **Distributivity of ◎.** Multiplying by any tripod number (`k` thirds of a turn and a size
`c ≥ 0`) distributes over `◎`. -/
theorem oplus_distrib {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (x y : Fin 3 → ℝ) :
    turn^[k] (c • oplus x y) = oplus (turn^[k] (c • x)) (turn^[k] (c • y)) := by
  rw [← oplus_scale hc]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, oplus_turn]

/-! ## §5  What the arms can and cannot do

The tug of war in general; two arms behave exactly like the real line (so brackets can only matter
when all three arms occur); every equation `a ◎ z = b` can be solved; and three impossibility results:
no associative operation obeys the stipulations, nothing associative maps onto the arms, and the
arms have no exponential.  (The three-sign tug of war is the `s = 3` case of the "multisign algebra"
of Aliaga-Rojas, Landero-Sepúlveda and Inostroza-Ponta, arXiv:2512.05421.) -/

theorem pt_zero (i : Fin 3) : pt i 0 = 0 := by simp [pt]

set_option linter.unusedSimpArgs false in
/-- **Tug of war.** On different arms the larger amount wins by the difference. -/
theorem tug {i j : Fin 3} (hij : i ≠ j) {r s : ℝ} (hs : 0 ≤ s) (h : s ≤ r) :
    oplus (pt i r) (pt j s) = pt i (r - s) := by
  have hr : 0 ≤ r := hs.trans h
  have hrs : 0 ≤ r - s := sub_nonneg.mpr h
  funext k
  fin_cases i <;> fin_cases j <;> (try simp at hij) <;> fin_cases k <;>
    simp [oplus, retract, med, pt, min_eq_right h, max_eq_left h, min_eq_left h, max_eq_right h,
      min_eq_right hs, max_eq_left hs, min_eq_left hs, max_eq_right hs,
      min_eq_right hr, max_eq_left hr, min_eq_left hr, max_eq_right hr,
      max_eq_left hrs, hs, hr, h]

theorem tug' {i j : Fin 3} (hij : i ≠ j) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    oplus (pt i r) (pt j s) = pt j (s - r) := by
  rw [oplus_comm]; exact tug (Ne.symm hij) hr h

/-- Equal amounts on different arms cancel. -/
theorem cancel {i j : Fin 3} (hij : i ≠ j) {t : ℝ} (ht : 0 ≤ t) : oplus (pt i t) (pt j t) = 0 := by
  rw [tug hij ht le_rfl, sub_self, pt_zero]

/-- The line through arms `i` and `j`: `t ≥ 0` sits on arm `i`, `t < 0` on arm `j`. -/
noncomputable def line (i j : Fin 3) (t : ℝ) : Fin 3 → ℝ := if 0 ≤ t then pt i t else pt j (-t)

/-- **Two arms are the real line.** On the arms `i ≠ j`, `◎` is ordinary addition. -/
theorem line_add {i j : Fin 3} (hij : i ≠ j) (a b : ℝ) :
    oplus (line i j a) (line i j b) = line i j (a + b) := by
  unfold line
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [if_pos ha, if_pos hb, if_pos (add_nonneg ha hb), oplus_same_arm i ha hb]
  · rw [if_pos ha, if_neg hb]
    by_cases hab : 0 ≤ a + b
    · rw [if_pos hab, tug hij (by linarith) (by linarith)]; ring_nf
    · rw [if_neg hab, tug' hij ha (by linarith)]; ring_nf
  · rw [if_neg ha, if_pos hb]
    by_cases hab : 0 ≤ a + b
    · rw [if_pos hab, tug' (Ne.symm hij) (by linarith) (by linarith)]; ring_nf
    · rw [if_neg hab, tug (Ne.symm hij) hb (by linarith)]; ring_nf
  · rw [if_neg ha, if_neg hb, if_neg (by linarith),
      oplus_same_arm j (by linarith) (by linarith)]; ring_nf

/-- **Brackets don't matter on two arms.** Any three numbers drawn from two arms associate; so
`oplus_not_assoc` needs all three arms. -/
theorem assoc_two_arms {i j : Fin 3} (hij : i ≠ j) (a b c : ℝ) :
    oplus (oplus (line i j a) (line i j b)) (line i j c)
      = oplus (line i j a) (oplus (line i j b) (line i j c)) := by
  rw [line_add hij, line_add hij, line_add hij, line_add hij, add_assoc]

/-- **Every equation `a ◎ z = b` has a solution** (on the arms). -/
theorem solvable (i k : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ z, oplus (pt i r) z = pt k s := by
  have hi : pt i r = line i (i + 1) r := by simp [line, hr]
  by_cases hik : i = k
  · subst hik
    have h1 : i ≠ i + 1 := by fin_cases i <;> decide
    refine ⟨line i (i + 1) (s - r), ?_⟩
    rw [hi, line_add h1]
    simp [line, hs]
  · have hk : pt k s = line i k (-s) := by
      by_cases h0 : s = 0
      · subst h0; simp [line, pt_zero]
      · simp [line, show ¬ (0 ≤ -s) by
          intro h; exact h0 (le_antisymm (by linarith) hs)]
    have hi' : pt i r = line i k r := by simp [line, hr]
    refine ⟨line i k (-s - r), ?_⟩
    rw [hi', line_add hik, hk]; ring_nf

/-- **Question B.** No associative operation with `0` neutral can let `+1` cancel both `|1` and `−1`
(Stipulation 3): that would force `|1 = −1`. -/
theorem no_assoc_combination (f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hassoc : ∀ x y z, f (f x y) z = f x (f y z)) (hl : ∀ x, f 0 x = x) (hr : ∀ x, f x 0 = x)
    (h1 : f (pt 1 1) (pt 0 1) = 0) (h2 : f (pt 0 1) (pt 2 1) = 0) : False := by
  have : pt 1 1 = pt 2 1 := by
    calc pt 1 1 = f (pt 1 1) 0 := (hr _).symm
      _ = f (pt 1 1) (f (pt 0 1) (pt 2 1)) := by rw [h2]
      _ = f (f (pt 1 1) (pt 0 1)) (pt 2 1) := (hassoc _ _ _).symm
      _ = pt 2 1 := by rw [h1, hl]
  have := congrFun this 1
  simp [pt] at this

/-- **Nothing associative covers the arms.** If `f` turns the addition of an associative structure
`G` into `◎`, its image cannot contain `+1`, `|1` and `−1`.  In particular no "snap" of the plane
is additive: snapping must wait until the end of a sum. -/
theorem no_additive_cover {G : Type*} [AddSemigroup G] (f : G → (Fin 3 → ℝ))
    (hf : ∀ x y, f (x + y) = oplus (f x) (f y))
    (a b c : G) (ha : f a = pt 0 1) (hb : f b = pt 2 1) (hc : f c = pt 1 1) : False := by
  apply oplus_not_assoc
  rw [← ha, ← hb, ← hc, ← hf, ← hf, ← hf, ← hf, add_assoc]

/-- **No exponential.** If `E` turns `◎` into multiplication in any group (on the arms), it is
constantly `1`: the two opposites force every value to square to `1`, and doubling then gives `1`. -/
theorem no_exponential {G : Type*} [Group G] (E : (Fin 3 → ℝ) → G)
    (hE : ∀ (i j : Fin 3) (r s : ℝ), 0 ≤ r → 0 ≤ s →
      E (oplus (pt i r) (pt j s)) = E (pt i r) * E (pt j s))
    (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) : E (pt i r) = 1 := by
  have E0 : E 0 = 1 := by
    have h := hE 0 0 0 0 le_rfl le_rfl
    rw [oplus_same_arm 0 le_rfl le_rfl, add_zero, pt_zero] at h
    exact (mul_eq_left.mp h.symm)
  have pair : ∀ a b : Fin 3, a ≠ b → ∀ t : ℝ, 0 ≤ t → E (pt a t) * E (pt b t) = 1 := by
    intro a b hab t ht
    rw [← hE a b t t ht ht, cancel hab ht, E0]
  have sq : ∀ t : ℝ, 0 ≤ t → E (pt i t) * E (pt i t) = 1 := by
    intro t ht
    have h1 : i + 1 ≠ i := by fin_cases i <;> decide
    have h2 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have h3 : i + 2 ≠ i := by fin_cases i <;> decide
    have e : E (pt i t) = E (pt (i + 2) t) :=
      mul_left_cancel ((pair _ _ h1 t ht).trans (pair _ _ h2 t ht).symm)
    calc E (pt i t) * E (pt i t) = E (pt (i + 2) t) * E (pt i t) := by rw [← e]
      _ = 1 := pair _ _ h3 t ht
  have h := hE i i (r / 2) (r / 2) (by linarith) (by linarith)
  rw [oplus_same_arm i (by linarith) (by linarith), add_halves] at h
  rw [h, sq _ (by linarith)]


/-! ## §6  The sign table is forced -/

/-- **The sign table is forced.** Any way of multiplying three signs in which one sign is "times one"
and every sign can be undone (a group of three elements) is cyclic and commutative: one sign is a
third of a turn and the other two thirds. The only freedom is which of the two you call `|`. -/
theorem sign_table_forced {G : Type*} [Group G] [Finite G] (h : Nat.card G = 3) :
    IsCyclic G ∧ ∀ a b : G, a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : IsCyclic G := isCyclic_of_prime_card h
  exact ⟨hc, fun a b => (@IsCyclic.commGroup G _ hc).mul_comm a b⟩

/-- **"− × − = −" is impossible** in any sign table where signs can be undone: a sign that
squares to itself is "times one". -/
theorem no_idempotent_sign {G : Type*} [Group G] (x : G) (h : x * x = x) : x = 1 :=
  mul_eq_left.mp h


/-! ## §7  Multiplying on the arms

A colour vector records how far to go along each arm (index `0 = +`, `1 = |`, `2 = −`, placed at the Plane's
`|²`).  Multiplying two vectors multiplies the amounts and *adds the turns*:
the amount on arm `i` times the amount on arm `j` lands on arm `i + j` (mod 3).  This is the
product of the group algebra `ℝ[C₃]`, i.e. the Plane's multiplication written in recipes
(`Plec.recipe_mul` in Plane.lean).  On the tripod it is exactly the community's `×`:
`mul (pt i r) (pt j s) = pt (i + j) (r * s)`. -/

/-- Multiplying colour vectors: amounts multiply and turns add. -/
def mul (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * y 0 + x 1 * y 2 + x 2 * y 1,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 2,
    x 0 * y 2 + x 1 * y 1 + x 2 * y 0]

/-- An **axial number**: a size `r ≥ 0` on one arm. -/
def IsArms (v : Fin 3 → ℝ) : Prop := ∃ (i : Fin 3) (r : ℝ), 0 ≤ r ∧ v = pt i r

theorem isArms_pt (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) : IsArms (pt i r) := ⟨i, r, hr, rfl⟩

/-- Two points agree only if both are `0`, or they are the same size on the same arm. -/
theorem pt_eq_iff {a b : Fin 3} {u v : ℝ} :
    pt a u = pt b v ↔ (u = 0 ∧ v = 0) ∨ (a = b ∧ u = v) := by
  constructor
  · intro h
    have ha := congrFun h a
    have hb := congrFun h b
    by_cases hab : a = b
    · subst hab; simp [pt] at ha; exact Or.inr ⟨rfl, ha⟩
    · simp [pt, hab, Ne.symm hab] at ha hb
      exact Or.inl ⟨ha, hb.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [pt]

/-- **Sizes multiply, turns add.** -/
theorem mul_pt (i j : Fin 3) (r s : ℝ) : mul (pt i r) (pt j s) = pt (i + j) (r * s) := by
  funext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [mul, pt]

/-- `×` is commutative (on all colour vectors, hence on the axes). -/
theorem mul_comm' (x y : Fin 3 → ℝ) : mul x y = mul y x := by
  funext k; fin_cases k <;> simp [mul] <;> ring

/-- `×` is associative. -/
theorem mul_assoc' (x y z : Fin 3 → ℝ) : mul (mul x y) z = mul x (mul y z) := by
  funext k; fin_cases k <;> simp [mul] <;> ring

/-- `+1` is "times one". -/
theorem one_mul' (x : Fin 3 → ℝ) : mul (pt 0 1) x = x := by
  funext k; fin_cases k <;> simp [mul, pt]

theorem mul_one' (x : Fin 3 → ℝ) : mul x (pt 0 1) = x := by rw [mul_comm', one_mul']

theorem mul_zero' (x : Fin 3 → ℝ) : mul x 0 = 0 := by
  funext k; fin_cases k <;> simp [mul]

/-- The axial system are closed under `×`. -/
theorem isArms_mul {x y : Fin 3 → ℝ} (hx : IsArms x) (hy : IsArms y) : IsArms (mul x y) := by
  obtain ⟨i, r, hr, rfl⟩ := hx
  obtain ⟨j, s, hs, rfl⟩ := hy
  exact ⟨i + j, r * s, mul_nonneg hr hs, mul_pt i j r s⟩

/-- **No zero divisors.** -/
theorem mul_eq_zero_arms {i j : Fin 3} {r s : ℝ} (h : mul (pt i r) (pt j s) = 0) : r = 0 ∨ s = 0 := by
  rw [mul_pt, ← pt_zero (i + j), pt_eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> exact mul_eq_zero.mp h

/-- **Every nonzero axial number can be undone by `×`**: `pt i r` times `pt (−i) (1/r)` is `+1`. -/
theorem mul_inv_arms (i : Fin 3) {r : ℝ} (hr : r ≠ 0) : mul (pt i r) (pt (-i) r⁻¹) = pt 0 1 := by
  rw [mul_pt, add_neg_cancel, mul_inv_cancel₀ hr]

/-- ... and the undoing number is unique.  Together with `isArms_mul`, `mul_assoc'`, `mul_comm'`
and `one_mul'`: **the nonzero axial numbers form a commutative group under `×`** (sizes form the
positive reals, turns form the three-element group). -/
theorem inv_unique {x y y' : Fin 3 → ℝ} (h : mul x y = pt 0 1) (h' : mul x y' = pt 0 1) : y = y' := by
  calc y = mul y (pt 0 1) := (mul_one' y).symm
    _ = mul y (mul x y') := by rw [h']
    _ = mul (mul x y) y' := by rw [← mul_assoc', mul_comm' y x]
    _ = y' := by rw [h, one_mul']

/-- Multiplying by `|1` is turning by a third (the `turn` of §4). -/
theorem turn_eq_mul (v : Fin 3 → ℝ) : turn v = mul (pt 1 1) v := by
  funext k; fin_cases k <;> (simp [turn, mul, pt]; try rfl)

theorem smul_eq_mul (c : ℝ) (v : Fin 3 → ℝ) : c • v = mul (pt 0 c) v := by
  funext k; fin_cases k <;> simp [mul, pt]

/-- Multiplying by `pt i c` is: scale by `c`, then turn `i` times. -/
theorem mul_pt_left (i : Fin 3) (c : ℝ) (v : Fin 3 → ℝ) :
    mul (pt i c) v = turn^[i.val] (c • v) := by
  fin_cases i
  · simp [smul_eq_mul]
  · simp [turn_eq_mul, smul_eq_mul, ← mul_assoc', mul_pt]
  · simp [turn_eq_mul, smul_eq_mul, ← mul_assoc', mul_pt]

theorem retract_turn_iter (k : ℕ) (v : Fin 3 → ℝ) : retract (turn^[k] v) = turn^[k] (retract v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', retract_turn, ih]

/-- **Snapping commutes with multiplying by an axial number.**  Multiplication by `z` stretches and
turns the whole sheet, and the tripod is carried onto itself. -/
theorem retract_mul {z : Fin 3 → ℝ} (hz : IsArms z) (v : Fin 3 → ℝ) :
    mul z (retract v) = retract (mul z v) := by
  obtain ⟨i, c, hc, rfl⟩ := hz
  rw [mul_pt_left, mul_pt_left, retract_turn_iter, retract_scale hc]

/-- **`×` distributes over the tug of war**, on both sides: `z(x ◎ y) = zx ◎ zy`. -/
theorem mul_oplus {z : Fin 3 → ℝ} (hz : IsArms z) (x y : Fin 3 → ℝ) :
    mul z (oplus x y) = oplus (mul z x) (mul z y) := by
  have e : mul z (x + y) = mul z x + mul z y := by
    funext k; fin_cases k <;> simp [mul] <;> ring
  rw [oplus, retract_mul hz, e, oplus]

theorem oplus_mul {z : Fin 3 → ℝ} (hz : IsArms z) (x y : Fin 3 → ℝ) :
    mul (oplus x y) z = oplus (mul x z) (mul y z) := by
  rw [mul_comm', mul_oplus hz, mul_comm' z, mul_comm' z]

/-- Multiplying by an axial number sends opposites to opposites. -/
theorem mul_opposite {z x y : Fin 3 → ℝ} (hz : IsArms z) (h : oplus x y = 0) :
    oplus (mul z x) (mul z y) = 0 := by
  rw [← mul_oplus hz, h, mul_zero']

/-! ### Squares and cubes on the arms -/

theorem two_mul_fin (i : Fin 3) : 2 * i + 2 * i = i := by fin_cases i <;> decide

/-- **Every axial number has a square root on the axes**: `pt (2i) (√r)`. -/
theorem sqrt_arms (i : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    mul (pt (2 * i) (Real.sqrt r)) (pt (2 * i) (Real.sqrt r)) = pt i r := by
  rw [mul_pt, two_mul_fin, Real.mul_self_sqrt hr]

/-- **... and only one.** Squaring is one-to-one on the axes, because doubling a turn can be
undone (2 is invertible mod 3).  So `√` is an honest function on the axes. -/
theorem sqrt_unique {j k i : Fin 3} {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : mul (pt j s) (pt j s) = pt i r) (h2 : mul (pt k t) (pt k t) = pt i r) :
    pt j s = pt k t := by
  rw [mul_pt] at h1 h2
  have h := h1.trans h2.symm
  rw [pt_eq_iff] at h
  rcases h with ⟨h0, h0'⟩ | ⟨hjk, hst⟩
  · rw [mul_self_eq_zero.mp h0, mul_self_eq_zero.mp h0', pt_zero, pt_zero]
  · have : j = k := by revert hjk; fin_cases j <;> fin_cases k <;> decide
    rw [this, (mul_self_inj hs ht).mp hst]

/-- **The axial system have no honest minus.**  The only axial number whose square is `+1` is `+1` itself:
the community's `−1` squares to `|1`, not to `+1`. -/
theorem sq_eq_one_arms {j : Fin 3} {s : ℝ} (hs : 0 ≤ s) (h : mul (pt j s) (pt j s) = pt 0 1) :
    pt j s = pt 0 1 :=
  sqrt_unique hs zero_le_one h (one_mul' _)

/-- `(−1)² = |1` on the axes, so the square root of `−1` is `|1` (and nothing else). -/
theorem neg_one_sq_arms : mul (pt 2 1) (pt 2 1) = pt 1 1 := by
  rw [mul_pt]; norm_num; rfl

theorem sqrt_neg_one_arms : mul (pt 1 1) (pt 1 1) = pt 2 1 := by
  rw [mul_pt]; norm_num; rfl

/-- **Every cube lies on the `+` arm.** -/
theorem cube_arms (j : Fin 3) (s : ℝ) : mul (mul (pt j s) (pt j s)) (pt j s) = pt 0 (s * s * s) := by
  rw [mul_pt, mul_pt]; congr 1; fin_cases j <;> decide

/-- So a nonzero number on the `|` or `−` arm has **no cube root** on the axes ... -/
theorem no_cube_root {i j : Fin 3} {r s : ℝ} (hi : i ≠ 0) (hr : r ≠ 0) :
    mul (mul (pt j s) (pt j s)) (pt j s) ≠ pt i r := by
  rw [cube_arms, Ne, pt_eq_iff]
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · exact hr h
  · exact hi h.symm

/-- ... while each `+r` has **three** cube roots, one on each arm. -/
theorem cube_roots (j : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    mul (mul (pt j (r ^ ((1 : ℝ) / 3))) (pt j (r ^ ((1 : ℝ) / 3)))) (pt j (r ^ ((1 : ℝ) / 3)))
      = pt 0 r := by
  rw [cube_arms]
  congr 1
  calc r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3)
        = (r ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by ring
    _ = (r ^ ((1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
    _ = r ^ ((1 : ℝ) / 3 * ((3 : ℕ) : ℝ)) := by rw [Real.rpow_mul hr]
    _ = r := by norm_num

/-! ### The mirror -/

/-- The mirror swaps the `|` and `−` arms and keeps `+`. -/
def mirror (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, v 2, v 1]

theorem med_swap (a b c : ℝ) : med a c b = med a b c := by
  simp only [med, max_def, min_def]
  split_ifs <;> linarith

/-- **The mirror respects `×`** ... -/
theorem mirror_mul (x y : Fin 3 → ℝ) : mirror (mul x y) = mul (mirror x) (mirror y) := by
  funext k; fin_cases k <;> simp [mirror, mul] <;> ring

/-- ... **and the tug of war**: swapping `|` and `−` everywhere changes no calculation. -/
theorem mirror_oplus (x y : Fin 3 → ℝ) : mirror (oplus x y) = oplus (mirror x) (mirror y) := by
  have e := med_swap (x 0 + y 0) (x 1 + y 1) (x 2 + y 2)
  funext k; fin_cases k <;> simp [mirror, oplus, retract, e]

/-! ## §8  Undoing on the arms -/

/-- The tug of war between two points, in one formula. -/
theorem oplus_pt (i k : Fin 3) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    oplus (pt i r) (pt k t) =
      if i = k then pt i (r + t) else if t ≤ r then pt i (r - t) else pt k (t - r) := by
  split_ifs with hik htr
  · subst hik; exact oplus_same_arm i hr ht
  · exact tug hik ht htr
  · exact tug' hik hr (le_of_lt (not_le.mp htr))

/-- On a fixed arm, different sizes give different answers. -/
theorem oplus_pt_inj {i k : Fin 3} {r t t' : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h : oplus (pt i r) (pt k t) = oplus (pt i r) (pt k t')) : t = t' := by
  rw [oplus_pt i k hr ht, oplus_pt i k hr ht'] at h
  split_ifs at h with hik h1 h2 h2 <;> rw [pt_eq_iff] at h <;>
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> first | linarith | exact absurd h3 hik | exact absurd h3.symm hik

/-- A solution on `a`'s own arm and a solution on another arm can only both be `0`. -/
theorem oplus_pt_cross {i k : Fin 3} (hik : i ≠ k) {r t t' : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (ht' : 0 ≤ t') (h : oplus (pt i r) (pt i t) = oplus (pt i r) (pt k t')) : t = 0 ∧ t' = 0 := by
  rw [oplus_pt i i hr.le ht, oplus_pt i k hr.le ht', if_pos rfl, if_neg hik] at h
  split_ifs at h with h1 <;> rw [pt_eq_iff] at h <;>
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith
  · exact absurd h3 hik

/-- **Undoing has at most two answers.**  Among any three axial solutions `z` of `a ◎ z = b`
(with `a ≠ 0`), two coincide.  With `solvable`: every equation has one or two solutions. -/
theorem at_most_two {i : Fin 3} {r : ℝ} (hr : 0 < r) {b : Fin 3 → ℝ}
    {k₁ k₂ k₃ : Fin 3} {t₁ t₂ t₃ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃)
    (e₁ : oplus (pt i r) (pt k₁ t₁) = b) (e₂ : oplus (pt i r) (pt k₂ t₂) = b)
    (e₃ : oplus (pt i r) (pt k₃ t₃) = b) :
    pt k₁ t₁ = pt k₂ t₂ ∨ pt k₁ t₁ = pt k₃ t₃ ∨ pt k₂ t₂ = pt k₃ t₃ := by
  -- same arm: equal sizes
  have same : ∀ {k : Fin 3} {t t' : ℝ}, 0 ≤ t → 0 ≤ t' →
      oplus (pt i r) (pt k t) = oplus (pt i r) (pt k t') → pt k t = pt k t' := by
    intro k t t' ht ht' h; rw [oplus_pt_inj hr.le ht ht' h]
  -- one on a's arm, one elsewhere: both zero
  have cross : ∀ {k : Fin 3} {t t' : ℝ}, i ≠ k → 0 ≤ t → 0 ≤ t' →
      oplus (pt i r) (pt i t) = oplus (pt i r) (pt k t') → pt i t = pt k t' := by
    intro k t t' hik ht ht' h
    obtain ⟨rfl, rfl⟩ := oplus_pt_cross hik hr ht ht' h
    rw [pt_zero, pt_zero]
  by_cases a12 : k₁ = k₂
  · subst a12; exact Or.inl (same h₁ h₂ (e₁.trans e₂.symm))
  by_cases a13 : k₁ = k₃
  · subst a13; exact Or.inr (Or.inl (same h₁ h₃ (e₁.trans e₃.symm)))
  by_cases a23 : k₂ = k₃
  · subst a23; exact Or.inr (Or.inr (same h₂ h₃ (e₂.trans e₃.symm)))
  have hi : i = k₁ ∨ i = k₂ ∨ i = k₃ := by
    revert a12 a13 a23; fin_cases i <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃ <;> decide
  rcases hi with rfl | rfl | rfl
  · exact Or.inl (cross a12 h₁ h₂ (e₁.trans e₂.symm))
  · exact Or.inl (cross (Ne.symm a12) h₂ h₁ (e₂.trans e₁.symm)).symm
  · exact Or.inr (Or.inl (cross (Ne.symm a13) h₃ h₁ (e₃.trans e₁.symm)).symm)

/-- **No subtraction can undo the tug of war.**  `+1 ◎ |1` and `−1 ◎ |1` are both `0`, so no rule
`s` can recover `x` from `x ◎ y` and `y`: the information is genuinely lost.  (Leppy's rule and
every other proposal must fail somewhere.) -/
theorem no_undo (s : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hs : ∀ x y, IsArms x → IsArms y → s (oplus x y) y = x) : False := by
  have a := hs (pt 0 1) (pt 1 1) (isArms_pt 0 zero_le_one) (isArms_pt 1 zero_le_one)
  have b := hs (pt 2 1) (pt 1 1) (isArms_pt 2 zero_le_one) (isArms_pt 1 zero_le_one)
  rw [cancel (by decide) zero_le_one] at a
  rw [cancel (by decide) zero_le_one] at b
  have := a.symm.trans b
  rw [pt_eq_iff] at this
  rcases this with ⟨h, -⟩ | ⟨h, -⟩
  · exact one_ne_zero h
  · exact absurd h (by decide)

/-- **Leppy's rule** `x − y := x ◎ (−1 × y)` does not undo: `(+1 − (−1)) ◎ (−1) = −1`, not `+1`. -/
theorem leppy_fails :
    oplus (oplus (pt 0 1) (mul (pt 2 1) (pt 2 1))) (pt 2 1) ≠ pt 0 1 := by
  rw [neg_one_sq_arms, cancel (by decide) zero_le_one, oplus_comm, oplus_zero 2 zero_le_one]
  intro h
  have := congrFun h 0
  simp [pt] at this

/-! ### The flat sum (earlier: the fair total) -/

/-- The flat sum of three numbers: add all the colours, then snap once. -/
noncomputable def fair (x y z : Fin 3 → ℝ) : Fin 3 → ℝ := retract (x + y + z)

/-- The flat sum does not care about order ... -/
theorem fair_comm₁ (x y z : Fin 3 → ℝ) : fair x y z = fair y x z := by simp [fair, add_comm x y]
theorem fair_comm₂ (x y z : Fin 3 → ℝ) : fair x y z = fair x z y := by simp [fair, add_assoc, add_comm y z]

/-- ... agrees with `◎` for two numbers ... -/
theorem fair_zero (x y : Fin 3 → ℝ) : fair x y 0 = oplus x y := by simp [fair, oplus]

/-- ... and `×` distributes over it. -/
theorem mul_fair {w : Fin 3 → ℝ} (hw : IsArms w) (x y z : Fin 3 → ℝ) :
    mul w (fair x y z) = fair (mul w x) (mul w y) (mul w z) := by
  have e : mul w (x + y + z) = mul w x + mul w y + mul w z := by
    funext k; fin_cases k <;> simp [mul] <;> ring
  rw [fair, retract_mul hw, e, fair]

/-- **No order is compatible with the tug of war.**  "Is `|` less than `−`?" cannot be settled by
any order that adding respects: `|1 ◎ +1` and `−1 ◎ +1` are both `0`, so either answer would give
`0 < 0`. -/
theorem no_ordered_tug (lt : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop) (irrefl : ∀ x, ¬ lt x x)
    (mono : ∀ x y z, lt x y → lt (oplus x z) (oplus y z))
    (total : lt (pt 1 1) (pt 2 1) ∨ lt (pt 2 1) (pt 1 1)) : False := by
  have e1 : oplus (pt 1 1) (pt 0 1) = 0 := cancel (by decide) zero_le_one
  have e2 : oplus (pt 2 1) (pt 0 1) = 0 := cancel (by decide) zero_le_one
  rcases total with h | h
  · have := mono _ _ (pt 0 1) h; rw [e1, e2] at this; exact irrefl _ this
  · have := mono _ _ (pt 0 1) h; rw [e1, e2] at this; exact irrefl _ this

/-! ### Negation never undoes itself

You can choose an opposite for every number (for example `x ↦ −1 × x`), but no choice is its own
undo: there is no `n` with `x ◎ n x = 0` and `n (n x) = x`.  The three numbers of size 1 would have
to be paired off, and three things cannot be paired.  (`community/identities.typ` §5.) -/

/-- An opposite of `pt i 1` lies on another arm and has size 1. -/
theorem opposite_of_unit {i k : Fin 3} {t : ℝ} (ht : 0 ≤ t)
    (h : oplus (pt i 1) (pt k t) = 0) : k ≠ i ∧ t = 1 := by
  have pt0 : ∀ {a : Fin 3} {u : ℝ}, pt a u = 0 → u = 0 := fun {a u} e => by
    have := congrFun e a; simpa [pt] using this
  by_cases hk : k = i
  · subst hk
    rw [oplus_same_arm k zero_le_one ht] at h
    have := pt0 h; linarith
  · refine ⟨hk, ?_⟩
    rcases le_total t 1 with hle | hle
    · rw [tug (Ne.symm hk) ht hle] at h; have := pt0 h; linarith
    · rw [tug' (Ne.symm hk) zero_le_one hle] at h; have := pt0 h; linarith

/-- **No negation undoes itself.** -/
theorem no_involutive_negation (n : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hA : ∀ x, IsArms x → IsArms (n x))
    (hz : ∀ x, IsArms x → oplus x (n x) = 0)
    (hnn : ∀ x, IsArms x → n (n x) = x) : False := by
  have step : ∀ i : Fin 3, ∃ k, k ≠ i ∧ n (pt i 1) = pt k 1 := by
    intro i
    obtain ⟨k, t, ht, e⟩ := hA _ (isArms_pt i zero_le_one)
    have h := hz _ (isArms_pt i zero_le_one)
    rw [e] at h
    obtain ⟨hk, rfl⟩ := opposite_of_unit ht h
    exact ⟨k, hk, e⟩
  choose f hf hn using step
  have inv : ∀ i, f (f i) = i := by
    intro i
    have h1 := hnn _ (isArms_pt i zero_le_one)
    rw [hn i, hn (f i)] at h1
    rcases pt_eq_iff.mp h1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h one_ne_zero
    · exact h
  -- a pairing of three things with nothing left over does not exist
  have key : ∀ g : Fin 3 → Fin 3, (∀ i, g i ≠ i) → (∀ i, g (g i) = i) → False := by decide
  exact key f hf inv

end Axial

#print axioms Axial.sign_table_forced
#print axioms Axial.no_idempotent_sign

#print axioms Axial.mul_assoc'
#print axioms Axial.mul_oplus
#print axioms Axial.sqrt_unique
#print axioms Axial.cube_roots
#print axioms Axial.at_most_two
#print axioms Axial.no_undo
#print axioms Axial.no_ordered_tug
#print axioms Axial.no_involutive_negation
