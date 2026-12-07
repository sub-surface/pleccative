/-
# The community's Typst notes on the Arms, in Lean

A line-by-line formalisation of the Discord's Typst write-up (combination ⊕, separation ⊖, triplication ⊗),
with the two corrections to separation discussed on the server. Self-contained: it does not import Arms.lean,
which models the same system as points of the plane; this file follows the Typst's own definitions instead.

Typst macro ↦ Lean name:   cm ↦ `cm` (⊕)   se ↦ `se` (⊖)   tr ↦ `tr` (⊗)   iden ↦ the `IsIdentity` predicate.

Conventions:
* A number is `0`, or a sign with a magnitude `m ∈ ℝ_{>0}`. 0 has no sign (so "+0 = |0 = −0" needs no proof).
* Signs are `ZMod 3`: `+` is 0, `|` is 1, `−` is 2 (the canon's order: `|` is a third of a turn, `−` two thirds).
-/
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OtoorsTypst

/-- The three signs, `ℤ/3`: `+` is 0, `|` is 1, `−` is 2. -/
abbrev Sign := ZMod 3

/-- A number: `0`, or a sign and a magnitude `m > 0`. -/
inductive ANum
  | zero : ANum
  | mk (s : Sign) (m : ℝ) (hm : 0 < m) : ANum

open ANum

instance : Zero ANum := ⟨zero⟩
@[simp] theorem zero_def : (0 : ANum) = zero := rfl

/-- `+1`, `|1`, `−1`. -/
def pOne : ANum := mk 0 1 one_pos
def bOne : ANum := mk 1 1 one_pos
def mOne : ANum := mk 2 1 one_pos

/-! ## Identities, for any operation -/

/-- `e` is an identity for `op`: `a op e = e op a = a` for every `a`. -/
def IsIdentity {α : Type*} (op : α → α → α) (e : α) : Prop := ∀ a, op a e = a ∧ op e a = a

/-- **An operation has at most one identity**: `e₁ = e₁ ∘ e₂ = e₂`. -/
theorem identity_unique {α : Type*} {op : α → α → α} {e₁ e₂ : α}
    (h₁ : IsIdentity op e₁) (h₂ : IsIdentity op e₂) : e₁ = e₂ :=
  (h₂ e₁).1.symm.trans (h₁ e₂).2

/-! ## Combination ⊕ (the tug of war) -/

/-- Binary combination, case by case as in the Typst (the `0` cases first, since `0` has no sign). -/
noncomputable def cm : ANum → ANum → ANum
  | zero, b => b
  | mk s m hm, zero => mk s m hm
  | mk s m hm, mk t n hn =>
    if s = t then mk s (m + n) (add_pos hm hn)
    else if h : n < m then mk s (m - n) (sub_pos.mpr h)
    else if h' : m < n then mk t (n - m) (sub_pos.mpr h')
    else zero

@[simp] theorem zero_cm (a : ANum) : cm zero a = a := by cases a <;> rfl
@[simp] theorem cm_zero (a : ANum) : cm a zero = a := by cases a <;> rfl

/-- `0` is an identity for ⊕, so by `identity_unique` it is the only one. -/
theorem zero_isIdentity : IsIdentity cm zero := fun a => ⟨cm_zero a, zero_cm a⟩

theorem cm_identity_eq_zero {e : ANum} (h : IsIdentity cm e) : e = zero :=
  identity_unique h zero_isIdentity

/-- Stronger: **one example is enough.** If `a ⊕ e = a` for a single number `a ≠ 0`, then `e = 0`. -/
theorem cm_eq_self {a e : ANum} (ha : a ≠ zero) (h : cm a e = a) : e = zero := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm =>
    cases e with
    | zero => rfl
    | mk t n hn =>
      exfalso
      simp only [cm] at h
      split_ifs at h <;> grind

/-- Combination is commutative. -/
theorem cm_comm (a b : ANum) : cm a b = cm b a := by
  cases a with
  | zero => simp
  | mk s m hm =>
    cases b with
    | zero => simp
    | mk t n hn =>
      simp only [cm]
      by_cases hst : s = t
      · subst hst; simp [add_comm]
      · have hts : t ≠ s := Ne.symm hst
        rcases lt_trichotomy m n with h | rfl | h
        · simp [hst, hts, h, not_lt.mpr h.le]
        · simp [hst, hts]
        · simp [hst, hts, h, not_lt.mpr h.le]

/-- Three numbers with the same sign: brackets don't matter. -/
theorem cm_assoc_same_sign (s : Sign) {m n k : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    cm (mk s m hm) (cm (mk s n hn) (mk s k hk)) = cm (cm (mk s m hm) (mk s n hn)) (mk s k hk) := by
  simp [cm, add_assoc]

/-- But with all three signs they do: `(+1 ⊕ |1) ⊕ −1 = −1` while `+1 ⊕ (|1 ⊕ −1) = +1`. -/
theorem cm_not_assoc :
    cm (cm pOne bOne) mOne = mOne ∧ cm pOne (cm bOne mOne) = pOne := by
  have h01 : (0 : Sign) ≠ 1 := by decide
  have h12 : (1 : Sign) ≠ 2 := by decide
  constructor <;> simp [cm, pOne, bOne, mOne, h01, h12]

/-! ### The shape of an equation `b ⊕ x = a` (used for separation) -/

theorem cm_mk_mk_eq_zero {t u : Sign} {n k : ℝ} {hn : 0 < n} {hk : 0 < k} :
    cm (mk t n hn) (mk u k hk) = zero ↔ t ≠ u ∧ n = k := by
  simp only [cm]
  split_ifs <;> grind

theorem cm_mk_mk_eq_mk {t u s : Sign} {n k m : ℝ} {hn : 0 < n} {hk : 0 < k} {hm : 0 < m} :
    cm (mk t n hn) (mk u k hk) = mk s m hm ↔
      (t = u ∧ s = t ∧ m = n + k) ∨ (t ≠ u ∧ k < n ∧ s = t ∧ m = n - k) ∨
      (t ≠ u ∧ n < k ∧ s = u ∧ m = k - n) := by
  simp only [cm]
  split_ifs <;> grind

/-! ## Triplication ⊗ -/

/-- Triplication: signs add (turns), magnitudes multiply; anything times `0` is `0`. -/
noncomputable def tr : ANum → ANum → ANum
  | zero, _ => zero
  | mk _ _ _, zero => zero
  | mk s m hm, mk t n hn => mk (s + t) (m * n) (mul_pos hm hn)

@[simp] theorem tr_zero (a : ANum) : tr a zero = zero := by cases a <;> rfl
@[simp] theorem zero_tr (a : ANum) : tr zero a = zero := rfl

theorem tr_comm (a b : ANum) : tr a b = tr b a := by
  cases a <;> cases b <;> simp [tr, add_comm, mul_comm]

theorem tr_assoc (a b c : ANum) : tr (tr a b) c = tr a (tr b c) := by
  cases a <;> cases b <;> cases c <;> simp [tr, add_assoc, mul_assoc]

/-- `+1` is the identity for ⊗ (and so the only one). -/
theorem pOne_isIdentity : IsIdentity tr pOne := by
  intro a; cases a <;> simp [tr, pOne]

/-- Every nonzero number has an inverse for ⊗: undo the size, turn back. -/
noncomputable def inv : ANum → ANum
  | zero => zero
  | mk s m hm => mk (-s) m⁻¹ (inv_pos.mpr hm)

theorem tr_inv {a : ANum} (ha : a ≠ zero) : tr a (inv a) = pOne := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm => simp [tr, inv, pOne, hm.ne']

/-- …and only one. -/
theorem inv_unique {a x : ANum} (h : tr a x = pOne) : x = inv a := by
  cases a with
  | zero => simp [pOne, tr] at h
  | mk s m hm =>
    cases x with
    | zero => simp [pOne, tr] at h
    | mk t n hn =>
      simp only [tr, pOne, inv, mk.injEq] at h ⊢
      refine ⟨by linear_combination h.1, ?_⟩
      field_simp; linarith [h.2]

/-! ## Separation ⊖ (combination's inverse)

`a ⊖ b` is **every** `x` with `b ⊕ x = a`. It is a set, because sometimes there are two answers. -/

/-- Separation: every `x` with `b ⊕ x = a`. -/
def se (a b : ANum) : Set ANum := {x | cm b x = a}

theorem mem_se {a b x : ANum} : x ∈ se a b ↔ cm b x = a := Iff.rfl

/-- The other two signs: any sign other than `t` is `t + 1` or `t + 2`. -/
theorem other_sign {t u : Sign} (h : t ≠ u) : u = t + 1 ∨ u = t + 2 := by
  revert t u; decide

theorem sign_add_one_ne (t : Sign) : t ≠ t + 1 := by revert t; decide
theorem sign_add_two_ne (t : Sign) : t ≠ t + 2 := by revert t; decide
theorem sign_add_one_ne_add_two (t : Sign) : t + 1 ≠ t + 2 := by revert t; decide

/-- `a ⊖ 0 = {a}`. -/
theorem se_zero_right (a : ANum) : se a zero = {a} := by
  ext x; simp [se]

/-- Different signs: one answer, on `a`'s ray, of size `m_a + m_b`.
(The Typst had `b`'s sign when `m_a < m_b`: but `−5 ⊕ −8 = −13`, while `−5 ⊕ +8 = +3`.) -/
theorem se_diff {s t : Sign} {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hst : s ≠ t) :
    se (mk s m hm) (mk t n hn) = {mk s (m + n) (add_pos hm hn)} := by
  ext x
  rcases x with _ | ⟨u, k, hk⟩ <;>
    simp only [se, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, cm, tr, bOne, mOne, mk.injEq,
      reduceCtorEq, mul_one, false_or, or_false] <;>
    (try split_ifs) <;> (try simp only [mk.injEq, reduceCtorEq]) <;>
    (try fin_cases u) <;> (try fin_cases s) <;> (try fin_cases t) <;> simp (config := { decide := true }) <;> grind

/-- Same sign, `m_a > m_b`: one answer, `(s, m_a − m_b)`. -/
theorem se_same_gt (s : Sign) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : n < m) :
    se (mk s m hm) (mk s n hn) = {mk s (m - n) (sub_pos.mpr h)} := by
  ext x
  rcases x with _ | ⟨u, k, hk⟩ <;>
    simp only [se, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, cm, tr, bOne, mOne, mk.injEq,
      reduceCtorEq, mul_one, false_or, or_false] <;>
    (try split_ifs) <;> (try simp only [mk.injEq, reduceCtorEq]) <;>
    (try fin_cases u) <;> (try fin_cases s) <;> (try fin_cases t) <;> simp (config := { decide := true }) <;> grind

/-- `a ⊖ a = {0}`. -/
theorem se_self (a : ANum) : se a a = {zero} := by
  ext x
  simp only [se, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    cases a with
    | zero => simpa using h
    | mk s m hm => exact cm_eq_self (by simp) h
  · rintro rfl; simp

/-- **Same sign, `m_a < m_b`: two answers**, on the other two rays, of size `m_b − m_a`.
(The Typst had one answer, `(s, m_b − m_a)`: but `|2 ⊕ |1 = |3`, not `|1`. Here `|1 ⊖ |2 = {+1, −1}`.) -/
theorem se_same_lt (s : Sign) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : m < n) :
    se (mk s m hm) (mk s n hn) =
      {mk (s + 1) (n - m) (sub_pos.mpr h), mk (s + 2) (n - m) (sub_pos.mpr h)} := by
  ext x
  simp only [se, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases x with _ | ⟨u, k, hk⟩
  · simp [cm, h.ne']
  · rw [cm_mk_mk_eq_mk, mk.injEq, mk.injEq]
    constructor
    · rintro (⟨-, -, h'⟩ | ⟨hsu, -, -, h'⟩ | ⟨hsu, -, h', -⟩)
      · linarith
      · rcases other_sign hsu with rfl | rfl
        · exact Or.inl ⟨rfl, by linarith⟩
        · exact Or.inr ⟨rfl, by linarith⟩
      · exact absurd h' hsu
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨sign_add_one_ne s, by linarith, rfl, by ring⟩)
      · exact Or.inr (Or.inl ⟨sign_add_two_ne s, by linarith, rfl, by ring⟩)

/-! ## Fission ⊘ (division): the inverse of fusion -/

/-- `a ⊘ b`: signs subtract, magnitudes divide. Only meaningful for `b ≠ 0` (dividing by `0` gives `0` here). -/
noncomputable def fi : ANum → ANum → ANum
  | zero, _ => zero
  | mk _ _ _, zero => zero
  | mk s m hm, mk t n hn => mk (s - t) (m / n) (div_pos hm hn)

/-- Fission undoes fusion: `(a ⊗ b) ⊘ b = a` for `b ≠ 0`. -/
theorem fi_tr {a b : ANum} (hb : b ≠ zero) : fi (tr a b) b = a := by
  cases a with
  | zero => cases b <;> rfl
  | mk s m hm =>
    cases b with
    | zero => exact absurd rfl hb
    | mk t n hn => simp [tr, fi, hn.ne']

/-- `+1 ⊘ a` is the inverse of `a`. -/
theorem fi_pOne (a : ANum) : fi pOne a = inv a := by
  cases a <;> simp [fi, pOne, inv]

/-! ## Fusion distributes over combination and separation

Fusing by `a` turns every number by the same amount and scales every size by the same factor. Turning keeps
"same sign" and "different signs" as they were, and scaling keeps "which size is bigger", so the tug of war
comes out the same either way round. -/

/-- `a ⊗ (b ⊕ c) = (a ⊗ b) ⊕ (a ⊗ c)`, for every `a`, `b`, `c` (including `0`). -/
theorem tr_cm (a b c : ANum) : tr a (cm b c) = cm (tr a b) (tr a c) := by
  rcases a with _ | ⟨s, m, hm⟩
  · simp
  rcases b with _ | ⟨t, n, hn⟩
  · simp [tr]
  rcases c with _ | ⟨u, k, hk⟩
  · simp [tr]
  by_cases htu : t = u
  · subst htu; simp [cm, tr, mul_add]
  · have h' : s + t ≠ s + u := by simpa using htu
    rcases lt_trichotomy k n with h | rfl | h
    · simp [cm, tr, htu, h', h, mul_lt_mul_iff_right₀ hm, mul_sub]
    · simp [cm, tr, htu, h']
    · simp [cm, tr, htu, h', h, not_lt.mpr h.le, mul_lt_mul_iff_right₀ hm, mul_sub]

/-- The other side, by commutativity: `(b ⊕ c) ⊗ a = (b ⊗ a) ⊕ (c ⊗ a)`. -/
theorem cm_tr (a b c : ANum) : tr (cm b c) a = cm (tr b a) (tr c a) := by
  simp only [tr_comm _ a]; exact tr_cm a b c

/-- Fusing by `a ≠ 0` can be undone: `a⁻¹ ⊗ (a ⊗ z) = z`. -/
theorem inv_tr_tr {a : ANum} (ha : a ≠ zero) (z : ANum) : tr (inv a) (tr a z) = z := by
  rw [← tr_assoc, tr_comm (inv a) a, tr_inv ha, (pOne_isIdentity z).2]

/-- `a ⊗ (b ⊖ c) = (a ⊗ b) ⊖ (a ⊗ c)` as sets, for `a ≠ 0`: fusing every answer of `b ⊖ c` by `a` gives
exactly the answers of `(a ⊗ b) ⊖ (a ⊗ c)`. -/
theorem tr_se {a : ANum} (ha : a ≠ zero) (b c : ANum) :
    tr a '' se b c = se (tr a b) (tr a c) := by
  ext x
  simp only [Set.mem_image, mem_se]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← tr_cm, hy]
  · intro hx
    refine ⟨tr (inv a) x, ?_, ?_⟩
    · calc cm c (tr (inv a) x) = tr (inv a) (tr a (cm c (tr (inv a) x))) := (inv_tr_tr ha _).symm
        _ = tr (inv a) (cm (tr a c) x) := by rw [tr_cm, ← tr_assoc, tr_inv ha, (pOne_isIdentity x).2]
        _ = b := by rw [hx, inv_tr_tr ha]
    · rw [← tr_assoc, tr_inv ha, (pOne_isIdentity x).2]

/-- Fission is fusing by the inverse. -/
theorem fi_eq_tr_inv (a b : ANum) : fi a b = tr a (inv b) := by
  cases a <;> cases b <;> simp [fi, tr, inv, sub_eq_add_neg, div_eq_mul_inv]

/-- So fission distributes on the right: `(a ⊕ b) ⊘ c = (a ⊘ c) ⊕ (b ⊘ c)`. -/
theorem fi_cm (a b c : ANum) : fi (cm a b) c = cm (fi a c) (fi b c) := by
  simp only [fi_eq_tr_inv]; exact cm_tr _ a b

/-! ## Exponentiation

For a whole-number exponent `n` (positive, zero or negative):

    a ^ n = (n · σ_a, m_a ^ n)

The sign is multiplied by `n` in `ℤ/3`, the magnitude is an ordinary power. This is repeated fusion
(`a ^ (n + 1) = a ^ n ⊗ a`), and a negative power is a fission (`a ^ (-n) = +1 ⊘ a ^ n`). -/

/-- Integer powers. `0 ^ 0 = +1`; `0 ^ n = 0` otherwise. -/
noncomputable def zpow : ANum → ℤ → ANum
  | zero, n => if n = 0 then pOne else zero
  | mk s m hm, n => mk ((n : Sign) * s) (m ^ n) (by positivity)

theorem zpow_zero (a : ANum) : zpow a 0 = pOne := by
  cases a <;> simp [zpow, pOne]

theorem zpow_one (a : ANum) : zpow a 1 = a := by
  cases a <;> simp [zpow]

/-- Powers add: `a ^ (p + q) = a ^ p ⊗ a ^ q`. -/
theorem zpow_add {a : ANum} (ha : a ≠ zero) (p q : ℤ) : zpow a (p + q) = tr (zpow a p) (zpow a q) := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm => simp only [zpow, tr, mk.injEq]; exact ⟨by push_cast; ring, zpow_add₀ hm.ne' p q⟩

/-- The recursive definition: `a ^ (n + 1) = a ^ n ⊗ a`. -/
theorem zpow_succ {a : ANum} (ha : a ≠ zero) (n : ℤ) : zpow a (n + 1) = tr (zpow a n) a := by
  rw [zpow_add ha, zpow_one]

/-- Powers multiply: `a ^ (p q) = (a ^ p) ^ q`. -/
theorem zpow_mul (s : Sign) {m : ℝ} (hm : 0 < m) (p q : ℤ) :
    zpow (mk s m hm) (p * q) = zpow (zpow (mk s m hm) p) q := by
  simp only [zpow, mk.injEq]; exact ⟨by push_cast; ring, _root_.zpow_mul m p q⟩

/-- Powers spread over fusion: `(a ⊗ b) ^ n = a ^ n ⊗ b ^ n`. -/
theorem tr_zpow (s t : Sign) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (k : ℤ) :
    zpow (tr (mk s m hm) (mk t n hn)) k = tr (zpow (mk s m hm) k) (zpow (mk t n hn) k) := by
  simp only [tr, zpow, mk.injEq]; exact ⟨by ring, mul_zpow m n k⟩

/-- A negative power is a fission: `a ^ (-n) = +1 ⊘ a ^ n`. -/
theorem zpow_neg {a : ANum} (ha : a ≠ zero) (n : ℤ) : zpow a (-n) = fi pOne (zpow a n) := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm => simp only [zpow, fi, pOne, mk.injEq]; exact ⟨by push_cast; ring, by rw [_root_.zpow_neg, one_div]⟩

/-- **The sign table.** Only `n mod 3` matters for the sign: every cube power lands on `+`. -/
theorem zpow_sign_three_mul (s : Sign) {m : ℝ} (hm : 0 < m) (k : ℤ) :
    zpow (mk s m hm) (3 * k) = mk 0 (m ^ (3 * k)) (by positivity) := by
  simp only [zpow, mk.injEq, and_true]; push_cast
  rw [show (3 : Sign) = 0 from rfl]; ring

theorem zpow_sign_add_three (s : Sign) {m : ℝ} (hm : 0 < m) (n : ℤ) :
    ∃ h, zpow (mk s m hm) (n + 3) = mk ((n : Sign) * s) (m ^ (n + 3)) h := by
  refine ⟨by positivity, ?_⟩
  simp only [zpow, mk.injEq, and_true]; push_cast
  rw [show (3 : Sign) = 0 from rfl]; ring

/-- A square has the sign of the inverse (squaring the sign is the mirror): `2 = -1` in `ℤ/3`. -/
theorem zpow_two_sign (s : Sign) {m : ℝ} (hm : 0 < m) :
    zpow (mk s m hm) 2 = mk (-s) (m ^ (2 : ℤ)) (by positivity) := by
  simp only [zpow, mk.injEq, and_true]
  rw [show ((2 : ℤ) : Sign) = -1 from rfl]; ring

/-! ### Roots: which fractional exponents work

A `q`-th root needs the sign to be divided by `q` in `ℤ/3`. That works when `3 ∤ q`
(`1/2 = 2` in `ℤ/3`, since `2 · 2 = 4 = 1`) and fails when `3 ∣ q`. -/

/-- The square root: halve the magnitude's power, and multiply the sign by `1/2 = 2`. -/
noncomputable def sqrt : ANum → ANum
  | zero => zero
  | mk s m hm => mk (2 * s) (Real.sqrt m) (Real.sqrt_pos.mpr hm)

theorem sqrt_sq (a : ANum) : tr (sqrt a) (sqrt a) = a := by
  cases a with
  | zero => rfl
  | mk s m hm =>
    simp only [sqrt, tr, mk.injEq]
    exact ⟨by revert s; decide, Real.mul_self_sqrt hm.le⟩

/-- **Every number has exactly one square root.** -/
theorem sqrt_unique {a x : ANum} (h : tr x x = a) : x = sqrt a := by
  cases x with
  | zero => subst h; rfl
  | mk t n hn =>
    subst h
    simp only [tr, sqrt, mk.injEq]
    exact ⟨by revert t; decide, (Real.sqrt_mul_self hn.le).symm⟩

/-- Cubes always land on `+` … -/
theorem cube_sign (t : Sign) {n : ℝ} (hn : 0 < n) :
    tr (tr (mk t n hn) (mk t n hn)) (mk t n hn) = mk 0 (n * n * n) (by positivity) := by
  simp only [tr, mk.injEq, and_true]; revert t; decide

/-- … so a number off the `+` ray has no cube root (the exponent `1/3` cannot work). -/
theorem no_cube_root {s : Sign} (hs : s ≠ 0) {m : ℝ} (hm : 0 < m) (x : ANum) :
    tr (tr x x) x ≠ mk s m hm := by
  cases x with
  | zero => simp [tr]
  | mk t n hn => rw [cube_sign]; intro h; simp only [mk.injEq] at h; exact hs h.1.symm

/-- **No real (or rational) exponent for a base off the `+` ray.** If `x ↦ E x` turns `+` into `⊗`
(`E (x + y) = E x ⊗ E y`), then `E 1` has sign `+`, because `E 1 = E (1/3) ⊗ E (1/3) ⊗ E (1/3)` is a cube.
So `a ^ x` for every real `x` exists only for `a` on the `+` ray, where it is `(+, m ^ x)`. -/
theorem no_real_exponential (E : ℝ → ANum) (hE : ∀ x y, E (x + y) = tr (E x) (E y))
    {s : Sign} {m : ℝ} {hm : 0 < m} (h1 : E 1 = mk s m hm) : s = 0 := by
  have h3 : E 1 = tr (tr (E (1 / 3)) (E (1 / 3))) (E (1 / 3)) := by
    rw [← hE, ← hE]; norm_num
  by_contra hs
  exact no_cube_root hs hm _ (h3.symm.trans h1)

/-- On the `+` ray every real exponent works: `(+, m) ^ x = (+, m ^ x)`, and powers add. -/
noncomputable def rpow (m : ℝ) (hm : 0 < m) (x : ℝ) : ANum := mk 0 (m ^ x) (Real.rpow_pos_of_pos hm x)

theorem rpow_add (m : ℝ) (hm : 0 < m) (x y : ℝ) : rpow m hm (x + y) = tr (rpow m hm x) (rpow m hm y) := by
  simp only [rpow, tr, mk.injEq]; exact ⟨by ring, Real.rpow_add hm x y⟩

/-! ## The logarithm: fusion becomes adding

An Arms number other than `0` is a sign and a positive size, so `log a = (σ_a, ln m_a)` lands in
`ℤ/3 × ℝ`, where fusing becomes adding. Powers become multiplying by the exponent, which is why the exponent
has to make sense in `ℤ/3` (whole numbers do; `1/2 = 2` does; `1/3` does not). -/

/-- The logarithm of a nonzero number: its sign and the natural log of its size (`0 ↦ (0, 0)` by convention). -/
noncomputable def lg : ANum → Sign × ℝ
  | zero => (0, 0)
  | mk s m _ => (s, Real.log m)

theorem lg_tr (s t : Sign) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    lg (tr (mk s m hm) (mk t n hn)) = lg (mk s m hm) + lg (mk t n hn) := by
  simp [lg, tr, Real.log_mul hm.ne' hn.ne']

theorem lg_zpow (s : Sign) {m : ℝ} (hm : 0 < m) (n : ℤ) :
    lg (zpow (mk s m hm) n) = ((n : Sign) * s, n * Real.log m) := by
  simp [lg, zpow, Real.log_zpow]

/-- Nothing is lost: two nonzero numbers with the same logarithm are equal. -/
theorem lg_inj (s t : Sign) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : lg (mk s m hm) = lg (mk t n hn)) :
    mk s m hm = mk t n hn := by
  simp only [lg, Prod.mk.injEq] at h
  simp only [mk.injEq]
  exact ⟨h.1, Real.log_injOn_pos hm hn h.2⟩

/-! ## Pleconators

The Discord proposal: a "pleconator" `p` of `a` with `p ⊗ a = +1` **and** `p ⊗ (+1 ⊘ a) = +1`, a second
multiplicative inverse. In the Arms it exists only for `a = +1` (where it is `+1`): fusion is associative, so
an inverse is unique, and the two conditions together force `a ⊗ a = +1`. -/

theorem pleconator {p a : ANum} (h1 : tr p a = pOne) (h2 : tr p (inv a) = pOne) : a = pOne := by
  cases a with
  | zero => simp [pOne] at h1
  | mk s m hm =>
    have hp : p = inv (mk s m hm) := inv_unique (by rw [tr_comm]; exact h1)
    subst hp
    have h3 := sqrt_unique h2
    simp only [inv, sqrt, pOne, mk.injEq, mul_zero, Real.sqrt_one, neg_eq_zero, inv_eq_one] at h3
    simp only [pOne, mk.injEq]
    exact h3

/-! ## Opposites

The two answers of `0 ⊖ b` are `b ⊗ |1` and `b ⊗ −1`: the Typst's `b tr ml 1`, made precise. -/

theorem se_zero_left {t : Sign} {n : ℝ} (hn : 0 < n) :
    se zero (mk t n hn) = {tr (mk t n hn) bOne, tr (mk t n hn) mOne} := by
  ext x
  simp only [se, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, tr, bOne, mOne, mul_one]
  rcases x with _ | ⟨u, k, hk⟩
  · simp [cm]
  · rw [cm_mk_mk_eq_zero, mk.injEq, mk.injEq]
    constructor
    · rintro ⟨htu, rfl⟩
      rcases other_sign htu with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨sign_add_one_ne t, rfl⟩
      · exact ⟨sign_add_two_ne t, rfl⟩

/-- Every nonzero number has exactly two opposites. -/
theorem two_opposites {t : Sign} {n : ℝ} (hn : 0 < n) :
    tr (mk t n hn) bOne ≠ tr (mk t n hn) mOne := by
  simp only [tr, bOne, mOne, ne_eq, mk.injEq, not_and]
  intro h; exact absurd h (sign_add_one_ne_add_two t)

/-- **Separation always has an answer, and never more than two.** -/
theorem se_nonempty (a b : ANum) : (se a b).Nonempty := by
  cases b with
  | zero => rw [se_zero_right]; exact Set.singleton_nonempty _
  | mk t n hn =>
    cases a with
    | zero => rw [se_zero_left hn]; exact Set.insert_nonempty _ _
    | mk s m hm =>
      by_cases hst : s = t
      · subst hst
        rcases lt_trichotomy n m with h | rfl | h
        · rw [se_same_gt s hm hn h]; exact Set.singleton_nonempty _
        · exact ⟨zero, by simp [se, cm]⟩
        · rw [se_same_lt s hm hn h]; exact Set.insert_nonempty _ _
      · rw [se_diff hm hn hst]; exact Set.singleton_nonempty _

theorem se_ncard_le_two (a b : ANum) : (se a b).ncard ≤ 2 := by
  cases b with
  | zero => simp [se_zero_right]
  | mk t n hn =>
    cases a with
    | zero => rw [se_zero_left hn]; exact (Set.ncard_insert_le _ _).trans (by simp)
    | mk s m hm =>
      by_cases hst : s = t
      · subst hst
        rcases lt_trichotomy n m with h | rfl | h
        · simp [se_same_gt s hm hn h]
        · simp [se_self]
        · rw [se_same_lt s hm hn h]; exact (Set.ncard_insert_le _ _).trans (by simp)
      · simp [se_diff hm hn hst]

end OtoorsTypst
