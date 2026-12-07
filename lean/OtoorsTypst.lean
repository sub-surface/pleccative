/-
# An analysis of triaxial arithmetic: the Lean certificate

This file checks the mathematics of `otoors.typ` (Otoor's "An analysis of triaxial arithmetic", with the
community's review notes), result by result. The two are kept in step:

* every theorem here is cited in the document by name (or is a helper used by a cited proof here), and
* every name the document cites is here.

`python tools/otoors_cert.py` checks both, asks Lean which axioms each result rests on, and writes the map
`lean/OtoorsTypst.md` and the certificate `lean/OtoorsTypst.cert.json` that the document prints at the end.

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

namespace OtoorsTypst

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

/-! ## §8 Patterns in the tables -/

/-- **Fusion table + diffusion table = twice the column**: `(a + b) + (a − b) = 2a`, the sign of `a²`. -/
theorem table_add (a b : Sign) : (a + b) + (a - b) = 2 * a := by ring

/-- **Fusion table − diffusion table = twice the row**: `(a + b) − (a − b) = 2b`, the sign of `b²`. -/
theorem table_sub (a b : Sign) : (a + b) - (a - b) = 2 * b := by ring

end OtoorsTypst
