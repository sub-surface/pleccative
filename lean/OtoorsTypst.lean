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
