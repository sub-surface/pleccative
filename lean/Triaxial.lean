/-
# An analysis of triaxial arithmetic: the Lean certificate

This file checks the mathematics of `otoors.typ` (Otoor's "An analysis of triaxial arithmetic", with the
community's review notes), result by result. The two are kept in step:

* every theorem here is cited in the document by name (or is a helper used by a cited proof here), and
* every name the document cites is here.

`python tools/triaxial_cert.py` checks both, asks Lean which axioms each result rests on, and writes the map
`lean/Triaxial.md` and the certificate `lean/Triaxial.cert.json` that the document prints at the end.

Self-contained: imports only Mathlib. Names follow the document's Typst macros:

    cm  ⊕  combination      se  ⊖  separation
    fu  ⊗  fusion           fi  ⊘  diffusion

Conventions, as in the document:
* A triaxial number is `0`, or a sign with a magnitude `m > 0`. `0` has no sign.
* Signs are `ZMod 3`: `+` is 0, `−` is 1, `|` is 2.
-/
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Triaxial

/-! ## §1 Triaxial numbers -/

/-- The three signs are `ℤ/3`: `+` is 0, `−` is 1, `|` is 2. -/
abbrev Sign := ZMod 3

/-- A triaxial number: `0`, or a sign and a magnitude `m > 0`. Equality is equality of the pair, and `0`
has no sign, so "`+0 = −0 = |0`" needs no proof: there is only one `0`. -/
inductive ANum
  | zero : ANum
  | mk (s : Sign) (m : ℝ) (hm : 0 < m) : ANum

open ANum

/-- The unit number `+1`. -/
def pOne : ANum := mk 0 1 one_pos
/-- The unit number `−1`. -/
def mOne : ANum := mk 1 1 one_pos
/-- The unit number `|1`. -/
def bOne : ANum := mk 2 1 one_pos

/-! ## §2 Operations: identities and inverses -/

/-- `e` is a two-sided identity for `op`: `a op e = e op a = a` for every `a`. -/
def IsIdentity {α : Type*} (op : α → α → α) (e : α) : Prop := ∀ a, op a e = a ∧ op e a = a

/-- **An operation has at most one two-sided identity**: `e₁ = e₁ ∘ e₂ = e₂`. -/
theorem identity_unique {α : Type*} {op : α → α → α} {e₁ e₂ : α}
    (h₁ : IsIdentity op e₁) (h₂ : IsIdentity op e₂) : e₁ = e₂ :=
  (h₂ e₁).1.symm.trans (h₁ e₂).2

/-- **If brackets don't matter, inverses are unique.** In an associative operation with identity `e`,
`x ∘ a = e` and `a ∘ y = e` force `x = y`. -/
theorem inverse_unique {α : Type*} {op : α → α → α} {e : α} (he : IsIdentity op e)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) {a x y : α}
    (hx : op x a = e) (hy : op a y = e) : x = y :=
  calc x = op x e := ((he x).1).symm
    _ = op x (op a y) := by rw [hy]
    _ = op (op x a) y := (assoc x a y).symm
    _ = op e y := by rw [hx]
    _ = y := (he y).2

/-! ## §3 Combination ⊕ and separation ⊖ -/

/-- **Combination** (the tug of war): same sign, sizes add; different signs, the bigger size wins by the
difference; equal sizes on different rays cancel to `0`. `0` is handled first because it has no sign. -/
noncomputable def cm : ANum → ANum → ANum
  | zero, b => b
  | mk s m hm, zero => mk s m hm
  | mk s m hm, mk t n hn =>
    if s = t then mk s (m + n) (add_pos hm hn)
    else if h : n < m then mk s (m - n) (sub_pos.mpr h)
    else if h' : m < n then mk t (n - m) (sub_pos.mpr h')
    else zero

/-- `0 ⊕ a = a`. -/
@[simp] theorem zero_cm (a : ANum) : cm zero a = a := by cases a <;> rfl
/-- `a ⊕ 0 = a`. -/
@[simp] theorem cm_zero (a : ANum) : cm a zero = a := by cases a <;> rfl

/-- `0` is the identity of combination. -/
theorem zero_isIdentity : IsIdentity cm zero := fun a => ⟨cm_zero a, zero_cm a⟩

/-- **One example is enough**: if `a ⊕ e = a` for a single `a ≠ 0`, then `e = 0`. -/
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

/-- Combination is commutative: `a ⊕ b = b ⊕ a`. -/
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

/-- Three numbers on one ray: brackets don't matter. -/
theorem cm_assoc_same_sign (s : Sign) {m n k : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    cm (mk s m hm) (cm (mk s n hn) (mk s k hk)) = cm (cm (mk s m hm) (mk s n hn)) (mk s k hk) := by
  simp [cm, add_assoc]

/-- **Brackets matter** in general: `(+1 ⊕ |1) ⊕ −1 = −1` but `+1 ⊕ (|1 ⊕ −1) = +1`. -/
theorem cm_not_assoc :
    cm (cm pOne bOne) mOne = mOne ∧ cm pOne (cm bOne mOne) = pOne := by
  have h02 : (0 : Sign) ≠ 2 := by decide
  have h21 : (2 : Sign) ≠ 1 := by decide
  constructor <;> simp [cm, pOne, bOne, mOne, h02, h21]

/-- When two nonzero numbers combine to `0`: different signs, equal sizes. -/
theorem cm_mk_mk_eq_zero {t u : Sign} {n k : ℝ} {hn : 0 < n} {hk : 0 < k} :
    cm (mk t n hn) (mk u k hk) = zero ↔ t ≠ u ∧ n = k := by
  simp only [cm]
  split_ifs <;> grind

/-- When two nonzero numbers combine to a given nonzero number: the three lines of the definition. -/
theorem cm_mk_mk_eq_mk {t u s : Sign} {n k m : ℝ} {hn : 0 < n} {hk : 0 < k} {hm : 0 < m} :
    cm (mk t n hn) (mk u k hk) = mk s m hm ↔
      (t = u ∧ s = t ∧ m = n + k) ∨ (t ≠ u ∧ k < n ∧ s = t ∧ m = n - k) ∨
      (t ≠ u ∧ n < k ∧ s = u ∧ m = k - n) := by
  simp only [cm]
  split_ifs <;> grind

/-- **Separation**: `a ⊖ b` is the set of every `x` with `b ⊕ x = a`. -/
def se (a b : ANum) : Set ANum := {x | cm b x = a}

/-- `x` is an answer of `a ⊖ b` exactly when `b ⊕ x = a`. -/
theorem mem_se {a b x : ANum} : x ∈ se a b ↔ cm b x = a := Iff.rfl

/-- Any sign other than `t` is `t + 1` or `t + 2`. -/
theorem other_sign {t u : Sign} (h : t ≠ u) : u = t + 1 ∨ u = t + 2 := by
  revert t u; decide

/-- `t ≠ t + 1`. -/
theorem sign_add_one_ne (t : Sign) : t ≠ t + 1 := by revert t; decide
/-- `t ≠ t + 2`. -/
theorem sign_add_two_ne (t : Sign) : t ≠ t + 2 := by revert t; decide
/-- `t + 1 ≠ t + 2`: the two other signs are different. -/
theorem sign_add_one_ne_add_two (t : Sign) : t + 1 ≠ t + 2 := by revert t; decide

/-- Separation, `b = 0`: `a ⊖ 0 = {a}`. -/
theorem se_zero_right (a : ANum) : se a zero = {a} := by
  ext x; simp [se]

/-- Separation, **`a = 0`, `b ≠ 0`** (the case missing from the Typst): the two *opposites* of `b`, the
numbers of the same size on the two other rays. -/
theorem se_zero_left {t : Sign} {n : ℝ} (hn : 0 < n) :
    se zero (mk t n hn) = {mk (t + 1) n hn, mk (t + 2) n hn} := by
  ext x
  simp only [se, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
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

/-- **Every nonzero number has exactly two opposites.** -/
theorem two_opposites {t : Sign} {n : ℝ} (hn : 0 < n) : (se zero (mk t n hn)).ncard = 2 := by
  rw [se_zero_left, Set.ncard_pair]
  simp only [ne_eq, mk.injEq, not_and]
  intro h; exact absurd h (sign_add_one_ne_add_two t)

/-- Separation, different signs: one answer, on `a`'s ray, of size `m_a + m_b`. -/
theorem se_diff {s t : Sign} {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hst : s ≠ t) :
    se (mk s m hm) (mk t n hn) = {mk s (m + n) (add_pos hm hn)} := by
  ext x
  rcases x with _ | ⟨u, k, hk⟩ <;>
    simp only [se, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, cm, mk.injEq,
      reduceCtorEq, false_or, or_false] <;>
    (try split_ifs) <;> (try simp only [mk.injEq, reduceCtorEq]) <;>
    (try fin_cases u) <;> (try fin_cases s) <;> (try fin_cases t) <;> simp (config := { decide := true }) <;> grind

/-- Separation, same sign, `m_a > m_b`: one answer, `(σ, m_a − m_b)`. -/
theorem se_same_gt (s : Sign) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : n < m) :
    se (mk s m hm) (mk s n hn) = {mk s (m - n) (sub_pos.mpr h)} := by
  ext x
  rcases x with _ | ⟨u, k, hk⟩ <;>
    simp only [se, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, cm, mk.injEq,
      reduceCtorEq, false_or, or_false] <;>
    (try split_ifs) <;> (try simp only [mk.injEq, reduceCtorEq]) <;>
    (try fin_cases u) <;> (try fin_cases s) <;> (try fin_cases t) <;> simp (config := { decide := true }) <;> grind

/-- Separation, `a = b`: `a ⊖ a = {0}`. -/
theorem se_self (a : ANum) : se a a = {zero} := by
  ext x
  simp only [se, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    cases a with
    | zero => simpa using h
    | mk s m hm => exact cm_eq_self (by simp) h
  · rintro rfl; simp

/-- Separation, **same sign, `m_a < m_b`: two answers**, on the two other rays, of size `m_b − m_a`. -/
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

/-- **Separation always has an answer.** -/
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

/-- **…and never more than two.** -/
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

/-! ### The tripod: distance and geometric combination -/

/-- The size `|x|` of a number (`0` for `0`). -/
noncomputable def size : ANum → ℝ
  | zero => 0
  | mk _ m _ => m

/-- **Distance along the tripod**: same ray, the gap; different rays, the path through `0`. -/
noncomputable def tdist : ANum → ANum → ℝ
  | zero, y => size y
  | mk _ m _, zero => m
  | mk s m _, mk t n _ => if s = t then |m - n| else m + n

/-- Halve a number's size: the point halfway between it and `0`. -/
noncomputable def half : ANum → ANum
  | zero => zero
  | mk s m hm => mk s (m / 2) (by positivity)

/-- Distance between two nonzero numbers, unfolded. -/
theorem tdist_mk_mk {s t : Sign} {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    tdist (mk s m hm) (mk t n hn) = if s = t then |m - n| else m + n := rfl

/-- The three ways two numbers on rays `s ≠ t` combine. -/
theorem cm_diff_gt {s t : Sign} (hst : s ≠ t) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : n < m) :
    cm (mk s m hm) (mk t n hn) = mk s (m - n) (sub_pos.mpr h) := by simp [cm, hst, h]
theorem cm_diff_lt {s t : Sign} (hst : s ≠ t) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : m < n) :
    cm (mk s m hm) (mk t n hn) = mk t (n - m) (sub_pos.mpr h) := by
  simp [cm, hst, h, not_lt.2 h.le]
theorem cm_diff_eq {s t : Sign} (hst : s ≠ t) {m : ℝ} (hm hn : 0 < m) :
    cm (mk s m hm) (mk t m hn) = zero := by simp [cm, hst]

/-- **Combination is twice the midpoint**: half of `x ⊕ y` lies exactly halfway along the tripod path
from `x` to `y`. -/
theorem half_cm_midpoint (x y : ANum) :
    tdist x (half (cm x y)) = tdist x y / 2 ∧ tdist (half (cm x y)) y = tdist x y / 2 := by
  rcases x with _ | ⟨s, m, hm⟩ <;> rcases y with _ | ⟨t, n, hn⟩
  · exact ⟨by simp [cm, half, tdist, size], by simp [cm, half, tdist, size]⟩
  · show tdist zero (mk t (n / 2) _) = n / 2 ∧ tdist (mk t (n / 2) _) (mk t n hn) = n / 2
    rw [tdist_mk_mk, if_pos rfl, abs_of_neg (by linarith)]
    exact ⟨rfl, by ring⟩
  · show tdist (mk s m hm) (mk s (m / 2) _) = m / 2 ∧ tdist (mk s (m / 2) _) zero = m / 2
    rw [tdist_mk_mk, if_pos rfl, abs_of_pos (by linarith)]
    exact ⟨by ring, rfl⟩
  · by_cases hst : s = t
    · subst hst
      have e : cm (mk s m hm) (mk s n hn) = mk s (m + n) (add_pos hm hn) := by simp [cm]
      rw [e, half, tdist_mk_mk, tdist_mk_mk, tdist_mk_mk, if_pos rfl, if_pos rfl, if_pos rfl,
        show m - (m + n) / 2 = (m - n) / 2 by ring, show (m + n) / 2 - n = (m - n) / 2 by ring,
        abs_div, abs_two]
      exact ⟨rfl, rfl⟩
    · rcases lt_trichotomy n m with h | h | h
      · rw [cm_diff_gt hst hm hn h, half, tdist_mk_mk, tdist_mk_mk, tdist_mk_mk, if_pos rfl,
          if_neg hst, if_neg hst, abs_of_pos (by linarith)]
        constructor <;> ring
      · subst h
        rw [cm_diff_eq hst hm hn, tdist_mk_mk, if_neg hst]
        refine ⟨?_, ?_⟩ <;> simp only [half, tdist, size] <;> ring
      · rw [cm_diff_lt hst hm hn h, half, tdist_mk_mk, tdist_mk_mk, tdist_mk_mk, if_pos rfl,
          if_neg hst, if_neg hst, abs_of_neg (by linarith)]
        constructor <;> ring

/-- Combining with `z` moves a number exactly `|z|` along the tripod: `d(y ⊕ z, y) = |z|`. -/
theorem tdist_cm_left (y z : ANum) : tdist (cm y z) y = size z := by
  rcases y with _ | ⟨s, m, hm⟩ <;> rcases z with _ | ⟨t, n, hn⟩
  · rfl
  · rfl
  · show tdist (mk s m hm) (mk s m hm) = 0
    rw [tdist_mk_mk, if_pos rfl, sub_self, abs_zero]
  · by_cases hst : s = t
    · subst hst
      have e : cm (mk s m hm) (mk s n hn) = mk s (m + n) (add_pos hm hn) := by simp [cm]
      rw [e, tdist_mk_mk, if_pos rfl, abs_of_pos (by linarith)]; simp [size]
    · rcases lt_trichotomy n m with h | h | h
      · rw [cm_diff_gt hst hm hn h, tdist_mk_mk, if_pos rfl, abs_of_neg (by linarith)]
        simp [size]
      · subst h; rw [cm_diff_eq hst hm hn]; rfl
      · rw [cm_diff_lt hst hm hn h, tdist_mk_mk, if_neg (Ne.symm hst)]; simp [size]

/-- **Separation measures distance**: every answer of `x ⊖ y` has size `d(x, y)`. -/
theorem size_of_mem_se {x y z : ANum} (h : z ∈ se x y) : size z = tdist x y := by
  have h' : cm y z = x := h
  rw [← h', tdist_cm_left]


theorem assoc_three_rays {s t u : Sign} (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cm (cm (mk s a ha) (mk t b hb)) (mk u c hc) = cm (mk s a ha) (cm (mk t b hb) (mk u c hc)) ↔
      a + c ≤ b := by
  have hts := Ne.symm hst; have hut := Ne.symm htu; have hus := Ne.symm hsu
  simp only [cm, hst, htu, if_false]
  split_ifs <;> simp only [cm, hsu, hts, hut, hus, if_false, zero_cm, cm_zero] <;> (try split_ifs) <;>
    simp_all <;> first | (constructor <;> intro <;> linarith) | (intro; linarith) | linarith | skip

/-- **On two rays brackets don't matter**: two rays are the real line. -/
theorem cm_assoc_two_rays {s t : Sign} (hst : s ≠ t) {u v w : Sign} (hu : u = s ∨ u = t) (hv : v = s ∨ v = t)
    (hw : w = s ∨ w = t) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cm (cm (mk u a ha) (mk v b hb)) (mk w c hc) = cm (mk u a ha) (cm (mk v b hb) (mk w c hc)) := by
  have hts := Ne.symm hst
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp only [cm, hst, hts, if_true, if_false] <;> (try split_ifs) <;>
    (try simp only [cm, hst, hts, if_true, if_false, zero_cm, cm_zero]) <;> (try split_ifs) <;> simp_all <;>
    first | linarith | ring | skip

/-- No operation repairs the brackets: `a ⊕ (b ⊕ c)` is not a function of `a ⊕ b` and `c`. -/
theorem no_assimilation : ¬ ∃ op : ANum → ANum → ANum, ∀ a b c, cm a (cm b c) = op (cm a b) c := by
  rintro ⟨op, h⟩
  have h01 : (0 : Sign) ≠ 1 := by decide
  have h12 : (1 : Sign) ≠ 2 := by decide
  have h1 := h (mk 0 1 one_pos) (mk 1 1 one_pos) (mk 2 (3 / 2) (by norm_num))
  have h2 := h (mk 0 2 two_pos) (mk 1 2 two_pos) (mk 2 (3 / 2) (by norm_num))
  rw [show cm (mk 0 2 two_pos) (mk 1 2 two_pos) = cm (mk 0 1 one_pos) (mk 1 1 one_pos) by
    simp [cm, h01], ← h1] at h2
  have h02 : (0 : Sign) ≠ 2 := by decide
  norm_num [cm, h01, h12, h02, h01.symm, h12.symm] at h2

/-- k's first case ("On Assimilation"): if `a` outweighs `b`, and `b` outweighs `c`, on three rays, then
`a ⊕ (b ⊕ c)` is an answer of `(a ⊕ b) ⊖ c`. -/
theorem k_case_one {s t u : Sign} (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : b < a) (hbc : c ≤ b) :
    cm (mk s a ha) (cm (mk t b hb) (mk u c hc)) ∈ se (cm (mk s a ha) (mk t b hb)) (mk u c hc) := by
  have hts := Ne.symm hst; have hut := Ne.symm htu; have hus := Ne.symm hsu
  show cm _ _ = _
  simp only [cm, hst, htu, hsu, hts, hut, hus, if_false, hab]; split_ifs <;>
    simp only [cm, hst, htu, hsu, hts, hut, hus, if_false, if_true, zero_cm, cm_zero] <;> (try split_ifs) <;>
    simp_all <;>
    first | linarith | (rw [dif_neg (by linarith), dif_pos (by linarith)]; simp only [mk.injEq, true_and]; ring) | skip

/-! ## §4 Fusion ⊗ and diffusion ⊘ -/

/-- **Fusion**: signs add (in `ℤ/3`), magnitudes multiply; anything fused with `0` is `0`. -/
noncomputable def fu : ANum → ANum → ANum
  | zero, _ => zero
  | mk _ _ _, zero => zero
  | mk s m hm, mk t n hn => mk (s + t) (m * n) (mul_pos hm hn)

/-- `a ⊗ 0 = 0`. -/
@[simp] theorem fu_zero (a : ANum) : fu a zero = zero := by cases a <;> rfl
/-- `0 ⊗ a = 0`. -/
@[simp] theorem zero_fu (a : ANum) : fu zero a = zero := rfl

/-- Fusion is commutative. -/
theorem fu_comm (a b : ANum) : fu a b = fu b a := by
  cases a <;> cases b <;> simp [fu, add_comm, mul_comm]

/-- Fusion is associative. -/
theorem fu_assoc (a b c : ANum) : fu (fu a b) c = fu a (fu b c) := by
  cases a <;> cases b <;> cases c <;> simp [fu, add_assoc, mul_assoc]

/-- `+1` is the identity of fusion. -/
theorem pOne_isIdentity : IsIdentity fu pOne := by
  intro a; cases a <;> simp [fu, pOne]

/-- **`+1` is the only identity of fusion, even one-sided**: if `a ⊗ e = a` for every `a`, then `e = +1`.
Take `a = +1`: `e ≠ 0` since `+1 ⊗ 0 = 0`, and `+1 ⊗ e = (0 + sg e, 1 · m e) = +1` forces sign `0`, size `1`.
No commutativity is needed (the left-sided version is the same with `e ⊗ +1`). -/
theorem fu_identity_unique {e : ANum} (h : ∀ a, fu a e = a) : e = pOne := by
  have h1 := h pOne
  cases e with
  | zero => simp [fu, pOne] at h1
  | mk s m hm => simp [fu, pOne] at h1 ⊢; exact h1

/-- The inverse of a nonzero number: turn back, undo the size. -/
noncomputable def inv : ANum → ANum
  | zero => zero
  | mk s m hm => mk (-s) m⁻¹ (inv_pos.mpr hm)

/-- `a ⊗ a⁻¹ = +1` for `a ≠ 0`. -/
theorem fu_inv {a : ANum} (ha : a ≠ zero) : fu a (inv a) = pOne := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm => simp [fu, inv, pOne, hm.ne']

/-- …and the inverse is unique. -/
theorem inv_unique {a x : ANum} (h : fu a x = pOne) : x = inv a := by
  cases a with
  | zero => simp [pOne, fu] at h
  | mk s m hm =>
    cases x with
    | zero => simp [pOne, fu] at h
    | mk t n hn =>
      simp only [fu, pOne, inv, mk.injEq] at h ⊢
      refine ⟨by linear_combination h.1, ?_⟩
      field_simp; linarith [h.2]

/-- **Diffusion**: signs subtract, magnitudes divide. (Meaningful for `b ≠ 0`; dividing by `0` gives `0`.) -/
noncomputable def fi : ANum → ANum → ANum
  | zero, _ => zero
  | mk _ _ _, zero => zero
  | mk s m hm, mk t n hn => mk (s - t) (m / n) (div_pos hm hn)

/-- Diffusion undoes fusion: `(a ⊗ b) ⊘ b = a` for `b ≠ 0`. -/
theorem fi_fu {a b : ANum} (hb : b ≠ zero) : fi (fu a b) b = a := by
  cases a with
  | zero => cases b <;> rfl
  | mk s m hm =>
    cases b with
    | zero => exact absurd rfl hb
    | mk t n hn => simp [fu, fi, hn.ne']

/-- Diffusion is fusing by the inverse: `a ⊘ b = a ⊗ b⁻¹`. -/
theorem fi_eq_fu_inv (a b : ANum) : fi a b = fu a (inv b) := by
  cases a <;> cases b <;> simp [fi, fu, inv, sub_eq_add_neg, div_eq_mul_inv]

/-- **Fusion distributes over combination**: `a ⊗ (b ⊕ c) = (a ⊗ b) ⊕ (a ⊗ c)`, for every `a`, `b`, `c`. -/
theorem fu_cm (a b c : ANum) : fu a (cm b c) = cm (fu a b) (fu a c) := by
  rcases a with _ | ⟨s, m, hm⟩
  · simp
  rcases b with _ | ⟨t, n, hn⟩
  · simp [fu]
  rcases c with _ | ⟨u, k, hk⟩
  · simp [fu]
  by_cases htu : t = u
  · subst htu; simp [cm, fu, mul_add]
  · have h' : s + t ≠ s + u := by simpa using htu
    rcases lt_trichotomy k n with h | rfl | h
    · simp [cm, fu, htu, h', h, mul_lt_mul_iff_right₀ hm, mul_sub]
    · simp [cm, fu, htu, h']
    · simp [cm, fu, htu, h', h, not_lt.mpr h.le, mul_lt_mul_iff_right₀ hm, mul_sub]

/-- …on the other side too: `(b ⊕ c) ⊗ a = (b ⊗ a) ⊕ (c ⊗ a)`. -/
theorem cm_fu (a b c : ANum) : fu (cm b c) a = cm (fu b a) (fu c a) := by
  simp only [fu_comm _ a]; exact fu_cm a b c

/-- Fusing by `a ≠ 0` can be undone: `a⁻¹ ⊗ (a ⊗ z) = z`. -/
theorem inv_fu_fu {a : ANum} (ha : a ≠ zero) (z : ANum) : fu (inv a) (fu a z) = z := by
  rw [← fu_assoc, fu_comm (inv a) a, fu_inv ha, (pOne_isIdentity z).2]

/-- **Fusion distributes over separation**, as sets: fusing every answer of `b ⊖ c` by `a ≠ 0` gives exactly
the answers of `(a ⊗ b) ⊖ (a ⊗ c)`. -/
theorem fu_se {a : ANum} (ha : a ≠ zero) (b c : ANum) :
    fu a '' se b c = se (fu a b) (fu a c) := by
  ext x
  simp only [Set.mem_image, mem_se]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← fu_cm, hy]
  · intro hx
    refine ⟨fu (inv a) x, ?_, ?_⟩
    · calc cm c (fu (inv a) x) = fu (inv a) (fu a (cm c (fu (inv a) x))) := (inv_fu_fu ha _).symm
        _ = fu (inv a) (cm (fu a c) x) := by rw [fu_cm, ← fu_assoc, fu_inv ha, (pOne_isIdentity x).2]
        _ = b := by rw [hx, inv_fu_fu ha]
    · rw [← fu_assoc, fu_inv ha, (pOne_isIdentity x).2]

/-- **Diffusion distributes on the right**: `(a ⊕ b) ⊘ c = (a ⊘ c) ⊕ (b ⊘ c)`. -/
theorem fi_cm (a b c : ANum) : fi (cm a b) c = cm (fi a c) (fi b c) := by
  simp only [fi_eq_fu_inv]; exact cm_fu _ a b

/-- **…but not on the left**: `+1 ⊘ (+1 ⊕ +1) = +½`, while `(+1 ⊘ +1) ⊕ (+1 ⊘ +1) = +2`. -/
theorem fi_not_left_distrib : fi pOne (cm pOne pOne) ≠ cm (fi pOne pOne) (fi pOne pOne) := by
  simp only [fi, cm, pOne, if_true, ne_eq, mk.injEq, not_and]
  intro _; norm_num

/-! ## §5 Powers -/

/-- **Whole-number powers**: `a ^ n = (n · σ_a, m_a ^ n)`, the sign multiplied by `n` in `ℤ/3`.
`0 ^ 0 = +1`; `0 ^ n = 0` otherwise. -/
noncomputable def zpow : ANum → ℤ → ANum
  | zero, n => if n = 0 then pOne else zero
  | mk s m hm, n => mk ((n : Sign) * s) (m ^ n) (by positivity)

/-- `a ^ 0 = +1`. -/
theorem zpow_zero (a : ANum) : zpow a 0 = pOne := by
  cases a <;> simp [zpow, pOne]

/-- `a ^ 1 = a`. -/
theorem zpow_one (a : ANum) : zpow a 1 = a := by
  cases a <;> simp [zpow]

/-- **Powers add**: `a ^ (p + q) = a ^ p ⊗ a ^ q`. -/
theorem zpow_add {a : ANum} (ha : a ≠ zero) (p q : ℤ) : zpow a (p + q) = fu (zpow a p) (zpow a q) := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm => simp only [zpow, fu, mk.injEq]; exact ⟨by push_cast; ring, zpow_add₀ hm.ne' p q⟩

/-- **A power is repeated fusion**: `a ^ (n + 1) = a ^ n ⊗ a` (Otoor's definition). -/
theorem zpow_succ {a : ANum} (ha : a ≠ zero) (n : ℤ) : zpow a (n + 1) = fu (zpow a n) a := by
  rw [zpow_add ha, zpow_one]

/-- **A negative power is a diffusion**: `a ^ (−n) = +1 ⊘ a ^ n`. -/
theorem zpow_neg {a : ANum} (ha : a ≠ zero) (n : ℤ) : zpow a (-n) = fi pOne (zpow a n) := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm => simp only [zpow, fi, pOne, mk.injEq]; exact ⟨by push_cast; ring, by rw [_root_.zpow_neg, one_div]⟩

/-- **Powers multiply**: `a ^ (p q) = (a ^ p) ^ q`. -/
theorem zpow_mul (s : Sign) {m : ℝ} (hm : 0 < m) (p q : ℤ) :
    zpow (mk s m hm) (p * q) = zpow (zpow (mk s m hm) p) q := by
  simp only [zpow, mk.injEq]; exact ⟨by push_cast; ring, _root_.zpow_mul m p q⟩

/-- **Powers spread over fusion**: `(a ⊗ b) ^ n = a ^ n ⊗ b ^ n`. -/
theorem fu_zpow (s t : Sign) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (k : ℤ) :
    zpow (fu (mk s m hm) (mk t n hn)) k = fu (zpow (mk s m hm) k) (zpow (mk t n hn) k) := by
  simp only [fu, zpow, mk.injEq]; exact ⟨by ring, mul_zpow m n k⟩

/-- **The sign repeats every three powers**: `a ^ (n + 3)` has the sign of `a ^ n`. -/
theorem zpow_sign_add_three (s : Sign) {m : ℝ} (hm : 0 < m) (n : ℤ) :
    ∃ h, zpow (mk s m hm) (n + 3) = mk ((n : Sign) * s) (m ^ (n + 3)) h := by
  refine ⟨by positivity, ?_⟩
  simp only [zpow, mk.injEq, and_true]; push_cast
  rw [show (3 : Sign) = 0 from rfl]; ring

/-- **A square has the sign of the inverse**: squaring swaps `−` and `|` (since `2 = −1` in `ℤ/3`). -/
theorem zpow_two_sign (s : Sign) {m : ℝ} (hm : 0 < m) :
    zpow (mk s m hm) 2 = mk (-s) (m ^ (2 : ℤ)) (by positivity) := by
  simp only [zpow, mk.injEq, and_true]
  rw [show ((2 : ℤ) : Sign) = -1 from rfl]; ring

/-- `(−1) ⊗ (−1) = |1` (not `+1`: that is the uniaxial answer). -/
theorem mOne_sq : fu mOne mOne = bOne := by
  simp only [fu, mOne, bOne, mk.injEq]; exact ⟨rfl, by norm_num⟩

/-- **Every cube lands on `+`**: `x ⊗ x ⊗ x` has sign `3 σ = 0`. -/
theorem cube_sign (t : Sign) {n : ℝ} (hn : 0 < n) :
    fu (fu (mk t n hn) (mk t n hn)) (mk t n hn) = mk 0 (n * n * n) (by positivity) := by
  simp only [fu, mk.injEq, and_true]; revert t; decide

/-- …so a number off the `+` ray is no cube: `−1` and `|1` have no cube root on the axes. -/
theorem no_cube_root {s : Sign} (hs : s ≠ 0) {m : ℝ} (hm : 0 < m) (x : ANum) :
    fu (fu x x) x ≠ mk s m hm := by
  cases x with
  | zero => simp [fu]
  | mk t n hn => rw [cube_sign]; intro h; simp only [mk.injEq] at h; exact hs h.1.symm

/-- The square root: the sign times `2` (which is `½` in `ℤ/3`), the ordinary root of the size. -/
noncomputable def sqrt : ANum → ANum
  | zero => zero
  | mk s m hm => mk (2 * s) (Real.sqrt m) (Real.sqrt_pos.mpr hm)

/-- `√a ⊗ √a = a`. -/
theorem sqrt_sq (a : ANum) : fu (sqrt a) (sqrt a) = a := by
  cases a with
  | zero => rfl
  | mk s m hm =>
    simp only [sqrt, fu, mk.injEq]
    exact ⟨by revert s; decide, Real.mul_self_sqrt hm.le⟩

/-- **Every number has exactly one square root** (no `±`): if `x ⊗ x = a` then `x = √a`. -/
theorem sqrt_unique {a x : ANum} (h : fu x x = a) : x = sqrt a := by
  cases x with
  | zero => subst h; rfl
  | mk t n hn =>
    subst h
    simp only [fu, sqrt, mk.injEq]
    exact ⟨by revert t; decide, (Real.sqrt_mul_self hn.le).symm⟩

/-- **No real exponent for a base off `+`.** If `x ↦ E x` turns `+` into `⊗`, then `E 1` is on `+`:
`E 1 = E(⅓) ⊗ E(⅓) ⊗ E(⅓)` is a cube. -/
theorem no_real_exponential (E : ℝ → ANum) (hE : ∀ x y, E (x + y) = fu (E x) (E y))
    {s : Sign} {m : ℝ} {hm : 0 < m} (h1 : E 1 = mk s m hm) : s = 0 := by
  have h3 : E 1 = fu (fu (E (1 / 3)) (E (1 / 3))) (E (1 / 3)) := by
    rw [← hE, ← hE]; norm_num
  by_contra hs
  exact no_cube_root hs hm _ (h3.symm.trans h1)

/-! ### Logarithms -/

/-- **The logarithm**: a nonzero number's sign, and the natural log of its size, in `ℤ/3 × ℝ`.
(`0 ↦ (0, 0)` by convention; `0` has no logarithm.) -/
noncomputable def lg : ANum → Sign × ℝ
  | zero => (0, 0)
  | mk s m _ => (s, Real.log m)

/-- **The logarithm turns fusion into adding**: `log (a ⊗ b) = log a + log b`. -/
theorem lg_fu {a b : ANum} (ha : a ≠ zero) (hb : b ≠ zero) : lg (fu a b) = lg a + lg b := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm =>
    cases b with
    | zero => exact absurd rfl hb
    | mk t n hn => simp [lg, fu, Real.log_mul hm.ne' hn.ne']

/-- **…and powers into multiplying**: `log (a ^ n) = n · log a`. -/
theorem lg_zpow (s : Sign) {m : ℝ} (hm : 0 < m) (n : ℤ) :
    lg (zpow (mk s m hm) n) = ((n : Sign) * s, n * Real.log m) := by
  simp [lg, zpow, Real.log_zpow]

/-- **Nothing is lost**: two nonzero numbers with the same logarithm are equal. -/
theorem lg_inj {a b : ANum} (ha : a ≠ zero) (hb : b ≠ zero) (h : lg a = lg b) : a = b := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm =>
    cases b with
    | zero => exact absurd rfl hb
    | mk t n hn =>
      simp only [lg, Prod.mk.injEq] at h
      simp only [mk.injEq]
      exact ⟨h.1, Real.log_injOn_pos hm hn h.2⟩

/-- **Every pair is a logarithm**: `(σ, x) = log (σ, eˣ)`. With `lg_fu` and `lg_inj`: the nonzero numbers
under fusion are the same group as `ℤ/3 × ℝ` under adding. -/
theorem lg_surj (p : Sign × ℝ) : lg (mk p.1 (Real.exp p.2) (Real.exp_pos _)) = p := by
  simp [lg]

/-- **A triaxial `ln` cannot keep the sign.** If `L` turns fusion into combination, then `L` gives the same
answer for `+m`, `−m` and `|m`. (So Otoor's `a ^ b = exp(b ⊗ ln a)` cannot tell `−2` from `+2`.) -/
theorem log_forgets_sign (L : ANum → ANum)
    (hL : ∀ a b, a ≠ zero → b ≠ zero → L (fu a b) = cm (L a) (L b))
    (s : Sign) {m : ℝ} (hm : 0 < m) : L (mk s m hm) = L (mk 0 m hm) := by
  have hp : pOne ≠ zero := by simp [pOne]
  have hmo : mOne ≠ zero := by simp [mOne]
  have hb : bOne ≠ zero := by simp [bOne]
  have h1 : L pOne = zero := by
    have := hL pOne pOne hp hp
    rw [show fu pOne pOne = pOne by simp [fu, pOne]] at this
    by_contra h
    exact h (cm_eq_self h this.symm)
  have hbb : L bOne = cm (L mOne) (L mOne) := by
    rw [← hL _ _ hmo hmo]; congr 1; simp only [fu, mOne, bOne, mk.injEq]; exact ⟨rfl, by norm_num⟩
  have hpp : L pOne = cm (L bOne) (L mOne) := by
    rw [← hL _ _ hb hmo]; congr 1; simp only [fu, mOne, bOne, pOne, mk.injEq]; exact ⟨rfl, by norm_num⟩
  have h2 : L mOne = zero := by
    rw [h1, hbb] at hpp
    rcases hx : L mOne with _ | ⟨t, k, hk⟩
    · rfl
    · rw [hx] at hpp; simp [cm] at hpp
  have h3 : L bOne = zero := by rw [hbb, h2]; simp
  have key : L (mk s 1 one_pos) = zero := by
    have : s = 0 ∨ s = 1 ∨ s = 2 := by revert s; decide
    rcases this with rfl | rfl | rfl
    exacts [h1, h2, h3]
  calc L (mk s m hm) = L (fu (mk s 1 one_pos) (mk 0 m hm)) := by congr 1; simp [fu]
    _ = cm (L (mk s 1 one_pos)) (L (mk 0 m hm)) := hL _ _ (by simp) (by simp)
    _ = L (mk 0 m hm) := by rw [key]; simp

/-! ### Exponent pairs -/

/-- **Exponent pairs**: `a ^ (k, x) = (k · σ_a, m_a ^ x)`. The first part (in `ℤ/3`) multiplies the sign,
the second (a real number) powers the size. Every value stays on an axis. -/
noncomputable def epow : ANum → Sign → ℝ → ANum
  | zero, _, _ => zero
  | mk s m hm, k, x => mk (k * s) (m ^ x) (Real.rpow_pos_of_pos hm x)

/-- A whole number `n` is the pair `(n mod 3, n)`. -/
theorem zpow_eq_epow (a : ANum) (ha : a ≠ zero) (n : ℤ) : zpow a n = epow a n n := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm => simp [zpow, epow, Real.rpow_intCast]

/-- **Pair exponents add**: `a ^ (e + f) = a ^ e ⊗ a ^ f`. -/
theorem epow_add {a : ANum} (ha : a ≠ zero) (k k' : Sign) (x x' : ℝ) :
    epow a (k + k') (x + x') = fu (epow a k x) (epow a k' x') := by
  cases a with
  | zero => exact absurd rfl ha
  | mk s m hm => simp only [epow, fu, mk.injEq]; exact ⟨by ring, Real.rpow_add hm x x'⟩

/-- **Pair exponents multiply**: `(a ^ e) ^ f = a ^ (e f)`. -/
theorem epow_mul (a : ANum) (k k' : Sign) (x x' : ℝ) :
    epow (epow a k x) k' x' = epow a (k' * k) (x * x') := by
  cases a with
  | zero => rfl
  | mk s m hm => simp only [epow, mk.injEq]; exact ⟨by ring, (Real.rpow_mul hm.le x x').symm⟩

/-- **Pair exponents spread over fusion**: `(a ⊗ b) ^ e = a ^ e ⊗ b ^ e`. -/
theorem fu_epow (a b : ANum) (k : Sign) (x : ℝ) : epow (fu a b) k x = fu (epow a k x) (epow b k x) := by
  cases a with
  | zero => rfl
  | mk s m hm =>
    cases b with
    | zero => rfl
    | mk t n hn => simp only [epow, fu, mk.injEq]; exact ⟨by ring, Real.mul_rpow hm.le hn.le⟩

/-- `(0, 1)` keeps the size and forgets the sign. -/
theorem epow_size (s : Sign) {m : ℝ} (hm : 0 < m) : epow (mk s m hm) 0 1 = mk 0 m hm := by
  simp [epow]

/-- **The mirror**: swap `−` and `|`, keep the size. -/
def mirror : ANum → ANum
  | zero => zero
  | mk s m hm => mk (-s) m hm

/-- `(2, 1)` is the mirror. -/
theorem mirror_eq_epow (a : ANum) : mirror a = epow a 2 1 := by
  cases a with
  | zero => rfl
  | mk s m hm => simp only [mirror, epow, Real.rpow_one, mk.injEq, and_true]; rw [show (2 : Sign) = -1 from rfl]; ring

/-- `(2, −1)` is the inverse. -/
theorem inv_eq_epow (a : ANum) : inv a = epow a 2 (-1) := by
  cases a with
  | zero => rfl
  | mk s m hm =>
    simp only [inv, epow, Real.rpow_neg_one, mk.injEq, and_true]; rw [show (2 : Sign) = -1 from rfl]; ring

/-- `(2, ½)` is the square root. -/
theorem sqrt_eq_epow (a : ANum) : sqrt a = epow a 2 (1 / 2) := by
  cases a with
  | zero => rfl
  | mk s m hm => simp [sqrt, epow, Real.sqrt_eq_rpow]

/-- **Which whole numbers have an inverse among exponent pairs**: exactly those not divisible by 3. (That is
why square roots always exist and cube roots don't.) -/
theorem exponent_unit_iff (n : ℤ) : IsUnit (((n : Sign), (n : ℝ)) : Sign × ℝ) ↔ ¬ (3 : ℤ) ∣ n := by
  rw [Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rintro h0
    exact h (by exact_mod_cast (show n = 0 by exact_mod_cast h0) ▸ dvd_zero 3)

/-! ## §6 η and μ: nine signs

BravoReturns: cubes always land on `+`, so `−1` and `|1` have no cube roots on the axes, just as `−1` has no
square root on the real line. Add them: `η³ = −1`, `μ³ = |1`. Their signs need ninths of a turn, so the signs
grow from `ℤ/3` to `ℤ/9`, with the old signs at `+ = 0`, `− = 3`, `| = 6`. Sizes are unchanged, so these facts
about signs are the whole story. -/

/-- Nine signs: ninths of a turn. -/
abbrev Sign9 := ZMod 9

/-- The old signs inside the nine: a third of a turn is three ninths (`+ ↦ 0`, `− ↦ 3`, `| ↦ 6`). -/
def toNine (s : Sign) : Sign9 := 3 * (s.val : Sign9)

/-- The old signs still fuse the same way inside the nine. -/
theorem toNine_add (s t : Sign) : toNine (s + t) = toNine s + toNine t := by revert s t; decide

/-- `η`: one ninth of a turn. -/
def eta : Sign9 := 1
/-- `μ`: two ninths of a turn. -/
def mu : Sign9 := 2

/-- `η³ = −1`. -/
theorem eta_cube : 3 * eta = toNine 1 := by decide
/-- `μ³ = |1`. -/
theorem mu_cube : 3 * mu = toNine 2 := by decide
/-- `μ = η²`. -/
theorem mu_eq_eta_sq : mu = 2 * eta := by decide
/-- `η⁴ = −η` (luna). -/
theorem eta_four : 4 * eta = toNine 1 + eta := by decide
/-- `η⁵ = −μ` (luna). -/
theorem eta_five : 5 * eta = toNine 1 + mu := by decide
/-- `η⁶ = |1 = μ³` (BravoReturns). -/
theorem eta_six : 6 * eta = toNine 2 ∧ 6 * eta = 3 * mu := by decide
/-- `μ² = η⁴ = −η` (not `η`). -/
theorem mu_sq : 2 * mu = toNine 1 + eta := by decide
/-- `η⁹ = +1`, and no smaller power of `η` is `+1`. -/
theorem eta_order : 9 * eta = 0 ∧ ∀ k : Fin 9, k ≠ 0 → (k.val : Sign9) * eta ≠ 0 := by decide
/-- `−1` has three cube roots among the nine signs: `η`, `−η`, `|η` (`1, 4, 7`). -/
theorem cube_roots_of_mOne : (Finset.univ.filter fun s : Sign9 => 3 * s = toNine 1) = {1, 4, 7} := by decide
/-- Every cube of a nine-sign is back on one of the three axes. -/
theorem cube_on_axes : ∀ s : Sign9, ∃ t : Sign, 3 * s = toNine t := by decide
/-- **`η` itself has no cube root among the nine signs** (so adding cube roots never ends). -/
theorem eta_no_cube_root : ∀ s : Sign9, 3 * s ≠ eta := by decide
/-- Squares still never collide: every nine-sign has exactly one square root. -/
theorem nine_sq_inj : ∀ s t : Sign9, 2 * s = 2 * t → s = t := by decide
/-- **No new fourth roots of `+1`**: `x⁴ = +1` only for `x = +1`, even with `η`. -/
theorem fourth_roots_of_one : ∀ s : Sign9, 4 * s = 0 → s = 0 := by decide

/-! ## §7 The category-theory view -/

/-- **The mirror respects combination**: swapping `−` and `|` before or after combining gives the same. -/
theorem mirror_cm (a b : ANum) : mirror (cm a b) = cm (mirror a) (mirror b) := by
  rcases a with _ | ⟨s, m, hm⟩ <;> rcases b with _ | ⟨t, n, hn⟩
  · rfl
  · rfl
  · rfl
  · simp only [cm, mirror, neg_inj]
    split_ifs <;> simp_all [mirror]

/-- **…and fusion.** -/
theorem mirror_fu (a b : ANum) : mirror (fu a b) = fu (mirror a) (mirror b) := by
  cases a <;> cases b <;> simp [fu, mirror, neg_add, add_comm]

/-- **Combination has no shadow in any group.** If `f` turns combination into a group's operation, then
`f` sends every number to the identity. -/
theorem cm_hom_trivial {G : Type*} [AddGroup G] (f : ANum → G)
    (hf : ∀ a b, f (cm a b) = f a + f b) (a : ANum) : f a = 0 := by
  have h0 : f zero = 0 := by
    have := hf zero zero
    simp only [zero_cm] at this
    simpa using this
  have hsq : ∀ (s : Sign) (m : ℝ) (hm : 0 < m), f (mk s m hm) + f (mk s m hm) = 0 := by
    intro s m hm
    have e1 : cm (mk (s + 1) m hm) (mk s m hm) = zero :=
      cm_mk_mk_eq_zero.mpr ⟨(sign_add_one_ne s).symm, rfl⟩
    have e2 : cm (mk (s + 1) m hm) (mk (s + 2) m hm) = zero :=
      cm_mk_mk_eq_zero.mpr ⟨sign_add_one_ne_add_two s, rfl⟩
    have e3 : cm (mk s m hm) (mk (s + 2) m hm) = zero :=
      cm_mk_mk_eq_zero.mpr ⟨sign_add_two_ne s, rfl⟩
    have h1 := hf (mk (s + 1) m hm) (mk s m hm)
    have h2 := hf (mk (s + 1) m hm) (mk (s + 2) m hm)
    have h3 := hf (mk s m hm) (mk (s + 2) m hm)
    rw [e1, h0] at h1; rw [e2, h0] at h2; rw [e3, h0] at h3
    have hxz : f (mk s m hm) = f (mk (s + 2) m hm) := add_left_cancel (h1.symm.trans h2)
    nth_rewrite 2 [hxz]; exact h3.symm
  cases a with
  | zero => exact h0
  | mk s m hm =>
    have e : mk s m hm = cm (mk s (m / 2) (by positivity)) (mk s (m / 2) (by positivity)) := by
      simp [cm]
    rw [e, hf]; exact hsq s _ _

/-- **No exponential turns combination into fusion**: if `E` never gives `0` and `E (a ⊕ b) = E a ⊗ E b`,
then `E` is the constant `+1`. (Take logarithms and use `cm_hom_trivial`.) -/
theorem no_exponential (E : ANum → ANum) (hE0 : ∀ a, E a ≠ zero)
    (hE : ∀ a b, E (cm a b) = fu (E a) (E b)) (a : ANum) : E a = pOne := by
  have h := cm_hom_trivial (fun x => lg (E x)) (fun x y => by show lg (E (cm x y)) = lg (E x) + lg (E y); rw [hE, lg_fu (hE0 x) (hE0 y)]) a
  exact lg_inj (hE0 a) (by simp [pOne]) (by rw [h]; simp [lg, pOne]; rfl)

/-- **Pleconators exist only for `+1`.** If `p ⊗ a = +1` and `p ⊗ a⁻¹ = +1`, then `a = +1`. -/
theorem pleconator {p a : ANum} (h1 : fu p a = pOne) (h2 : fu p (inv a) = pOne) : a = pOne := by
  cases a with
  | zero => simp [pOne] at h1
  | mk s m hm =>
    have hp : p = inv (mk s m hm) := inv_unique (by rw [fu_comm]; exact h1)
    subst hp
    have h3 := sqrt_unique h2
    simp only [inv, sqrt, pOne, mk.injEq, mul_zero, Real.sqrt_one, neg_eq_zero, inv_eq_one] at h3
    simp only [pOne, mk.injEq]
    exact h3

/-- **A size can't become a sign**: every additive map from the real line to the signs `ℤ/N` (three
signs, nine, twenty-seven, …) is zero, because `x = N · (x/N)` and `N` times any sign is `+`. -/
theorem no_size_to_sign (N : ℕ) [NeZero N] (f : ℝ →+ ZMod N) : f = 0 := by
  ext x
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : f x = N • f (x / N) := by
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ x hN]
  rw [AddMonoidHom.zero_apply, h, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **So powers keep positive numbers positive**: a power map that respects fusion is, through the
logarithm, an additive map of `ℤ/N × ℝ`; any such map sends the `+` line to itself. With three signs or
with any finite tower of `η`s, `2 ^ e` is positive for every exponent `e`. -/
theorem power_keeps_positive (N : ℕ) [NeZero N] (E : ZMod N × ℝ →+ ZMod N × ℝ) (y : ℝ) :
    (E (0, y)).1 = 0 := by
  have h := DFunLike.congr_fun
    (no_size_to_sign N ((AddMonoidHom.fst _ _).comp (E.comp (AddMonoidHom.inr _ _)))) y
  simpa using h

/-- **The circle can**: on the circle of turns, a size does become a turn (`π` turns into a half
turn, not `0`). This is the map behind `e^{iθ}`, and the first place `π` is needed. -/
theorem circle_turns : Real.Angle.coeHom Real.pi ≠ 0 := Real.Angle.pi_ne_zero

/-! ## §8 Patterns in the tables -/

/-- **Fusion table + diffusion table = twice the column**: `(a + b) + (a − b) = 2a`, the sign of `a²`. -/
theorem table_add (a b : Sign) : (a + b) + (a - b) = 2 * a := by ring

/-- **Fusion table − diffusion table = twice the row**: `(a + b) − (a − b) = 2b`, the sign of `b²`. -/
theorem table_sub (a b : Sign) : (a + b) - (a - b) = 2 * b := by ring

/-- **Adding the power table to itself**: `k` copies of the sign of `aⁿ` is the sign of `a^(kn)`.
Twice swaps the columns `1, 2`; three times is all `+`. -/
theorem table_pow_add (k n s : Sign) : k * (n * s) = (k * n) * s := by ring

/-- **Fusion plus power is a shifted power**: `(a + b) + ab + 1 = (a + 1)(b + 1)`. -/
theorem table_fu_pow (a b : Sign) : (a + b) + a * b + 1 = (a + 1) * (b + 1) := by ring

/-- **Turning a table over mirrors it**: the transpose of the diffusion table is its mirror,
`a − b = 2(b − a)` (`2` swaps `−` and `|`). The fusion table is its own transpose. -/
theorem table_transpose (a b : Sign) : a - b = 2 * (b - a) := by revert a b; decide

/-- **Every sign table is a polynomial**: e.g. the "same sign?" table is `1 − (a − b)²`. -/
theorem table_same_poly (a b : Sign) : (if a = b then 1 else 0) = 1 - (a - b) ^ 2 := by
  revert a b; decide

/-- One step of **Fibonacci on tables**: `(Tₙ, Tₙ₊₁) ↦ (Tₙ₊₁, Tₙ₊₁ + Tₙ)`, cell by cell. -/
def tstep {G : Type*} [Add G] (p : G × G) : G × G := (p.2, p.1 + p.2)

/-- **Four Fibonacci steps mirror any pair of tables, eight bring it back** (three signs). -/
theorem fib_tables_mirror (p : Sign × Sign) : tstep^[4] p = (2 * p.1, 2 * p.2) := by
  revert p; decide

/-- **With nine signs it takes twelve steps to mirror** (`8 = −1`), so twenty-four to come back. -/
theorem fib_tables_mirror_nine (p : ZMod 9 × ZMod 9) : tstep^[12] p = (8 * p.1, 8 * p.2) := by
  revert p; decide

/-- **Pascal's triangle by fusion**: apex `a`, `+1` outside, each cell the fusion of the two above. -/
noncomputable def fpas (a : ANum) : ℕ → ℕ → ANum
  | 0, 0 => a
  | 0, _ + 1 => pOne
  | n + 1, 0 => fpas a n 0
  | n + 1, k + 1 => fu (fpas a n k) (fpas a n (k + 1))

/-- **Every cell is a power of the apex**: cell `(n, k)` is `a ^ C(n, k)`, so the signs are Pascal's
triangle mod 3, a three-coloured Sierpiński triangle. -/
theorem fpas_eq_zpow {a : ANum} (ha : a ≠ zero) (n k : ℕ) : fpas a n k = zpow a (n.choose k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [fpas, zpow_one]
    | succ k => simp [fpas, zpow_zero]
  | succ n ih =>
    cases k with
    | zero => simp [fpas, ih]
    | succ k =>
      rw [fpas, ih, ih, ← zpow_add ha, Nat.choose_succ_succ]; push_cast; rfl

/-- Two unit numbers on one ray make a `2`. -/
theorem unit_same (s : Sign) : cm (mk s 1 one_pos) (mk s 1 one_pos) = mk s 2 two_pos := by
  simp only [cm, if_true, mk.injEq, true_and]; norm_num

/-- Two unit numbers on different rays cancel. -/
theorem unit_diff {s t : Sign} (h : s ≠ t) : cm (mk s 1 one_pos) (mk t 1 one_pos) = zero := by
  simp [cm, h]

/-- A `2` beats a `1` on another ray by `1`, from either side. -/
theorem two_one {s t : Sign} (h : s ≠ t) :
    cm (mk s 2 two_pos) (mk t 1 one_pos) = mk s 1 one_pos ∧
      cm (mk t 1 one_pos) (mk s 2 two_pos) = mk s 1 one_pos := by
  constructor
  · rw [cm_mk_mk_eq_mk]; right; left; exact ⟨h, by norm_num, rfl, by norm_num⟩
  · rw [cm_mk_mk_eq_mk]; right; right; exact ⟨Ne.symm h, by norm_num, rfl, by norm_num⟩

/-- **Where brackets matter, exactly**: for unit numbers, `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)` fails exactly
when the three signs are all different. -/
theorem unit_assoc_iff (s t u : Sign) :
    cm (cm (mk s 1 one_pos) (mk t 1 one_pos)) (mk u 1 one_pos) =
      cm (mk s 1 one_pos) (cm (mk t 1 one_pos) (mk u 1 one_pos)) ↔ ¬ (s ≠ t ∧ t ≠ u ∧ s ≠ u) := by
  by_cases hst : s = t
  · subst hst
    by_cases hsu : s = u
    · subst hsu; simp only [unit_same]; simp [cm]; norm_num
    · rw [unit_same, unit_diff hsu, (two_one hsu).1, cm_zero]; simp
  · by_cases htu : t = u
    · subst htu
      rw [unit_diff hst, unit_same, zero_cm, (two_one (Ne.symm hst)).2]; simp
    · by_cases hsu : s = u
      · subst hsu; rw [unit_diff hst, unit_diff htu, zero_cm, cm_zero]; simp
      · rw [unit_diff hst, unit_diff htu, zero_cm, cm_zero]
        simp [hst, htu, hsu, Ne.symm hsu]

/-! ## §9 The famous constants: φ, Fibonacci and the plastic number -/

/-- **The golden number on the axes**: `φ = (1 + √5)/2` on the `+` ray. -/
noncomputable def gold : ANum := mk 0 Real.goldenRatio Real.goldenRatio_pos

/-- `φ² = φ ⊕ +1`. -/
theorem gold_sq : zpow gold 2 = cm gold pOne := by
  simp only [zpow, gold, cm, pOne, if_true, mk.injEq]
  refine ⟨by simp, ?_⟩
  simp [Real.goldenRatio_sq]

/-- **The golden equation has one root on the axes**: if `x² = x ⊕ +1` then `x = φ`. -/
theorem gold_unique {x : ANum} (h : zpow x 2 = cm x pOne) : x = gold := by
  rcases x with _ | ⟨s, m, hm⟩
  · simp [zpow, cm, pOne] at h
  · have h2 : ((2 : ℤ) : Sign) = 2 := rfl
    have sg : ∀ s : Sign, s ≠ 0 → 2 * s ≠ s ∧ 2 * s ≠ 0 := by decide
    simp only [zpow, cm, pOne, h2, zpow_ofNat] at h
    split_ifs at h with h0 h1 h1'
    · subst h0
      simp only [mk.injEq] at h
      simp only [gold, mk.injEq, true_and]
      have h3 : (m - Real.goldenRatio) * (m + Real.goldenRatio - 1) = 0 := by
        linear_combination h.2 - Real.goldenRatio_sq
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · linarith [Real.one_lt_goldenRatio]
    · simp only [mk.injEq] at h
      exact absurd h.1 (sg s h0).1
    · simp only [mk.injEq] at h
      exact absurd h.1 (sg s h0).2

/-- `φ − 1 = 1/φ`. -/
theorem gold_sub_one : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring

/-- **`ψ` splits in two**: `+1 ⊖ φ` is the two opposites of `1/φ`, `−1/φ` and `|1/φ`. -/
theorem psi_two : se pOne gold =
    {mk 1 (Real.goldenRatio - 1) (sub_pos.mpr Real.one_lt_goldenRatio),
     mk 2 (Real.goldenRatio - 1) (sub_pos.mpr Real.one_lt_goldenRatio)} := by
  rw [show pOne = mk 0 1 one_pos from rfl, gold,
    se_same_lt 0 one_pos Real.goldenRatio_pos Real.one_lt_goldenRatio]
  simp only [zero_add]

/-- **Both `ψ`s add to `φ` to make `+1`** (`φ ⊕ ψ = +1`). -/
theorem gold_cm_psi {t : Sign} (ht : t ≠ 0) :
    cm gold (mk t (Real.goldenRatio - 1) (sub_pos.mpr Real.one_lt_goldenRatio)) = pOne := by
  show cm (mk 0 _ _) (mk t _ _) = mk 0 1 one_pos
  rw [cm_mk_mk_eq_mk]
  right; left
  exact ⟨fun h => ht h.symm, by linarith, rfl, by ring⟩

/-- **… and fuse with `φ` to an opposite of `+1`** (`φ ⊗ ψ = −1` or `|1`). -/
theorem gold_fu_psi (t : Sign) :
    fu gold (mk t (Real.goldenRatio - 1) (sub_pos.mpr Real.one_lt_goldenRatio)) = mk t 1 one_pos := by
  simp only [gold, fu, zero_add, mk.injEq, true_and]
  linear_combination Real.goldenRatio_sq

/-- **Neither `ψ` solves the golden equation**: the conjugate leaves it. -/
theorem psi_not_golden {t : Sign} (ht : t ≠ 0) :
    zpow (mk t (Real.goldenRatio - 1) (sub_pos.mpr Real.one_lt_goldenRatio)) 2 ≠
      cm (mk t (Real.goldenRatio - 1) (sub_pos.mpr Real.one_lt_goldenRatio)) pOne := by
  intro h
  have := gold_unique h
  simp only [gold, mk.injEq] at this
  exact ht this.1

/-- **The cube golden equation has a root on every ray**: `x³ = x ⊕ +1` exactly when `m³ = m + 1` on
`+` (the plastic number) or `m³ = 1 − m` on `−` and `|`. -/
theorem cube_golden_iff (s : Sign) {m : ℝ} (hm : 0 < m) :
    zpow (mk s m hm) 3 = cm (mk s m hm) pOne ↔ (s = 0 ∧ m ^ 3 = m + 1) ∨ (s ≠ 0 ∧ m ^ 3 = 1 - m) := by
  have h3 : ((3 : ℤ) : Sign) = 0 := rfl
  simp only [zpow, cm, pOne, h3, zero_mul, zpow_ofNat]
  split_ifs with h0 h1 h1'
  · subst h0; simp
  · simp only [mk.injEq]
    constructor
    · rintro ⟨h, -⟩; exact absurd h.symm h0
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h h0
      · nlinarith [pow_pos hm 3]
  · simp only [mk.injEq, true_and]
    constructor
    · intro h; exact Or.inr ⟨h0, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h h0
      · exact h
  · have hm1 : m = 1 := by linarith [not_lt.1 h1, not_lt.1 h1']
    subst hm1
    simp only [reduceCtorEq, false_iff, not_or, not_and]
    constructor
    · intro h; exact absurd h h0
    · intro _; norm_num

/-- **The plastic number** `ρ ≈ 1.3247`: exactly one size with `ρ³ = ρ + 1`. -/
theorem plastic_exists_unique : ∃! m : ℝ, 0 < m ∧ m ^ 3 = m + 1 := by
  obtain ⟨m, hm, hm3⟩ : ∃ m ∈ Set.Icc (1 : ℝ) 2, m ^ 3 - m - 1 = 0 := by
    have := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
      (f := fun m : ℝ => m ^ 3 - m - 1) (by fun_prop)
    exact this ⟨by norm_num, by norm_num⟩
  refine ⟨m, ⟨by linarith [hm.1], by linarith⟩, fun k ⟨hk, hk3⟩ => ?_⟩
  have hk1 : 1 < k := by nlinarith [sq_nonneg (k - 1), sq_nonneg k]
  have : (k - m) * (k ^ 2 + k * m + m ^ 2 - 1) = 0 := by linear_combination hk3 - hm3
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith [hm.1]

/-- **Its partner** `κ ≈ 0.6823`: exactly one size with `κ³ = 1 − κ`, sitting on `−` and on `|`. -/
theorem kappa_exists_unique : ∃! m : ℝ, 0 < m ∧ m ^ 3 = 1 - m := by
  obtain ⟨m, hm, hm3⟩ : ∃ m ∈ Set.Icc (0 : ℝ) 1, m ^ 3 + m - 1 = 0 := by
    have := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      (f := fun m : ℝ => m ^ 3 + m - 1) (by fun_prop)
    exact this ⟨by norm_num, by norm_num⟩
  have hm0 : 0 < m := by
    rcases hm.1.lt_or_eq with h | h
    · exact h
    · subst h; norm_num at hm3
  refine ⟨m, ⟨hm0, by linarith⟩, fun k ⟨hk, hk3⟩ => ?_⟩
  have : (k - m) * (k ^ 2 + k * m + m ^ 2 + 1) = 0 := by linear_combination hk3 - hm3
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith [sq_nonneg k, sq_nonneg m, mul_pos hk hm0]

/-- **Roots make sequences** (by distributivity): if `x ^ k = x ⊕ +1`, the powers of `x` obey
`x ^ (n + k) = x ^ (n + 1) ⊕ x ^ n`. With `k = 2`, `φ` gives Fibonacci; with `k = 3`, each of the three
roots gives Padovan. -/
theorem geom_of_root {x : ANum} (hx : x ≠ zero) {k : ℤ} (h : zpow x k = cm x pOne) (n : ℤ) :
    zpow x (n + k) = cm (zpow x (n + 1)) (zpow x n) := by
  rw [zpow_add hx, h, fu_cm, ← zpow_succ hx, (pOne_isIdentity _).1]

/-- **Fibonacci by combination**: `x₀ = a`, `x₁ = b`, `xₙ₊₂ = xₙ₊₁ ⊕ xₙ`. -/
noncomputable def cfib (a b : ANum) : ℕ → ANum
  | 0 => a
  | 1 => b
  | n + 2 => cm (cfib a b (n + 1)) (cfib a b n)

/-- **Fibonacci lives on every ray**: from `+1, +1` (or `σ1, σ1`) combination gives the Fibonacci numbers. -/
theorem cfib_one_one (s : Sign) (n : ℕ) :
    cfib (mk s 1 one_pos) (mk s 1 one_pos) n =
      mk s (Nat.fib (n + 1)) (by exact_mod_cast Nat.fib_pos.mpr n.succ_pos) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [cfib]
    | 1 => simp [cfib]
    | n + 2 =>
      rw [cfib, ih (n + 1) (by omega), ih n (by omega), cm_mk_mk_eq_mk]
      left
      refine ⟨rfl, rfl, ?_⟩
      rw [show n + 2 + 1 = (n + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring

/-- **The balanced tug of war**: from `+1` and `ψ` (`−1/φ` or `|1/φ`), combination-Fibonacci never
ends: it shrinks by `1/φ` each step, alternating between `+` and `ψ`'s ray. -/
theorem cfib_balanced {t : Sign} (ht : t ≠ 0) (n : ℕ) :
    cfib pOne (mk t Real.goldenRatio⁻¹ (inv_pos.mpr Real.goldenRatio_pos)) n =
      mk (if Even n then 0 else t) (Real.goldenRatio⁻¹ ^ n)
        (pow_pos (inv_pos.mpr Real.goldenRatio_pos) n) := by
  set r := Real.goldenRatio⁻¹ with hr
  have r0 : 0 < r := inv_pos.mpr Real.goldenRatio_pos
  have r1 : r < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have r2 : r * r + r = 1 := by
    rw [hr, ← gold_sub_one]; linear_combination Real.goldenRatio_sq
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [cfib, pOne]
    | 1 => simp [cfib]
    | n + 2 =>
      rw [cfib, ih (n + 1) (by omega), ih n (by omega), cm_mk_mk_eq_mk]
      right; right
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases he : Even n
        · have : ¬ Even (n + 1) := by simp [Nat.even_add_one, he]
          simp [he, this, ht]
        · have : Even (n + 1) := by simp [Nat.even_add_one, he]
          simp [he, this, Ne.symm ht]
      · rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos r0 n) r1
      · simp [Nat.even_add]
      · have e1 : r ^ (n + 2) = r ^ n * (r * r) := by ring
        have e2 : r ^ (n + 1) = r ^ n * r := by ring
        rw [e1, e2]; linear_combination (r ^ n) * r2

/-- **Binet's formula on the axes**: `φⁿ ⊖ ψₙ = √5 · Fₙ`, where `ψₙ` is the balanced sequence above
(either `ψ`). On the real line this is `Fₙ = (φⁿ − ψⁿ)/√5`. -/
theorem binet_axes {t : Sign} (ht : t ≠ 0) {n : ℕ} (hn : 0 < n) :
    se (zpow gold n) (cfib pOne (mk t Real.goldenRatio⁻¹ (inv_pos.mpr Real.goldenRatio_pos)) n) =
      {mk 0 (√5 * Nat.fib n) (mul_pos (by positivity) (by exact_mod_cast Nat.fib_pos.mpr hn))} := by
  have r0 : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hψ : Real.goldenConj = -Real.goldenRatio⁻¹ := by rw [Real.inv_goldenRatio]; ring
  have key : √5 * Nat.fib n = Real.goldenRatio ^ n - Real.goldenConj ^ n := by
    rw [Real.coe_fib_eq]; field_simp
  have hlt : Real.goldenRatio⁻¹ ^ n < Real.goldenRatio ^ n :=
    pow_lt_pow_left₀ (by linarith [inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio, Real.one_lt_goldenRatio])
      r0.le hn.ne'
  have e : zpow gold n = mk 0 (Real.goldenRatio ^ n) (pow_pos Real.goldenRatio_pos n) := by
    simp [zpow, gold]
  rw [cfib_balanced ht n, e]
  rcases Nat.even_or_odd n with he | ho
  · simp only [if_pos he]
    rw [se_same_gt 0 _ _ hlt]
    simp only [Set.singleton_eq_singleton_iff, mk.injEq, true_and]
    rw [key, hψ, neg_pow, he.neg_one_pow]; ring
  · simp only [if_neg (Nat.not_even_iff_odd.mpr ho)]
    rw [se_diff _ _ (Ne.symm ht)]
    simp only [Set.singleton_eq_singleton_iff, mk.injEq, true_and]
    rw [key, hψ, neg_pow, ho.neg_one_pow]; ring

/-- **φ is the pentagon's number**: `φ = 2 cos (π/5)`. -/
theorem gold_eq_two_cos : Real.goldenRatio = 2 * Real.cos (Real.pi / 5) := by
  rw [Real.cos_pi_div_five]; unfold Real.goldenRatio; ring

/-- **The doubling map swaps the golden pair**: `T(x) = x² − 2` sends `φ − 1 ↦ −φ ↦ φ − 1`
(`2 cos θ ↦ 2 cos 2θ`). -/
theorem gold_double :
    (Real.goldenRatio - 1) ^ 2 - 2 = -Real.goldenRatio ∧ (-Real.goldenRatio) ^ 2 - 2 = Real.goldenRatio - 1 := by
  constructor <;> linear_combination Real.goldenRatio_sq

/-- The nonagon numbers `θₖ = 2 cos (2πk/9)`, one for each ninth of a turn. -/
noncomputable def nona (k : ℕ) : ℝ := 2 * Real.cos (2 * Real.pi * k / 9)

/-- **The doubling map**: `θ₂ₖ = θₖ² − 2`. -/
theorem nona_double (k : ℕ) : nona (2 * k) = nona k ^ 2 - 2 := by
  unfold nona; push_cast
  rw [show 2 * Real.pi * (2 * k) / 9 = 2 * (2 * Real.pi * k / 9) by ring, Real.cos_two_mul]; ring

/-- **… cycles the nonagon triple**: `θ₁ ↦ θ₂ ↦ θ₄ ↦ θ₈ = θ₁`, a three-armed symmetry (the golden pair
only swaps). -/
theorem nona_cycle : nona 2 = nona 1 ^ 2 - 2 ∧ nona 4 = nona 2 ^ 2 - 2 ∧ nona 1 = nona 4 ^ 2 - 2 := by
  refine ⟨by simpa using nona_double 1, by simpa using nona_double 2, ?_⟩
  rw [← show nona (2 * 4) = nona 4 ^ 2 - 2 from nona_double 4]
  unfold nona; push_cast
  rw [show (2 : ℝ) * Real.pi * 8 / 9 = 2 * Real.pi - 2 * Real.pi * 1 / 9 by ring, Real.cos_two_pi_sub]

/-- **The nonagon's cubic**: `θ₁, θ₂, θ₄` are the three roots of `x³ − 3x + 1 = 0` (the triaxial cousin of
`x² + x − 1 = 0`, whose roots are the golden pair `φ − 1, −φ`). -/
theorem nona_cubic : ∀ k ∈ ({1, 2, 4} : Finset ℕ), nona k ^ 3 - 3 * nona k + 1 = 0 := by
  have h1 : nona 1 ^ 3 - 3 * nona 1 + 1 = 0 := by
    have h := Real.cos_three_mul (2 * Real.pi * (1 : ℕ) / 9)
    rw [show 3 * (2 * Real.pi * ((1 : ℕ) : ℝ) / 9) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at h
    unfold nona; linear_combination (-2) * h
  have step : ∀ x : ℝ, x ^ 3 - 3 * x + 1 = 0 → (x ^ 2 - 2) ^ 3 - 3 * (x ^ 2 - 2) + 1 = 0 :=
    fun x hx => by linear_combination (x ^ 3 - 3 * x - 1) * hx
  obtain ⟨c2, c4, -⟩ := nona_cycle
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact h1
  · rw [c2]; exact step _ h1
  · rw [c4, c2]; exact step _ (step _ h1)

end Triaxial
