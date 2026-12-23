/-
# Beyond the tripod: new results on combination, flat equations and maps

Companion to `paper/pleccative-algebra.typ`.  Self-contained: Mathlib only, no `sorry`, no new axioms.

* §1 `H S Γ`: a hedgehog with a ray for each `s : S` and magnitudes in an ordered group `Γ`; combination `cm`.
* §2 `cls_cm`, `semigroup_hom_factors`: the largest associative quotient of `(H S Γ, cm)` is `Γ / 2Γ`.
  For real magnitudes it is trivial; for whole-number magnitudes it is parity.
* §3 `hom_classify`: a map preserving combination is zero, or relabels rays injectively and rescales.
* §4 `mul_classify`: every multiplication distributing over combination is a cancellative sign table and a scale.
  `ring_hom_classify`: maps preserving both operations are the injective homomorphisms of sign groups.
* §5 `hom_prod`: a map from pairs that preserves combination depends on one coordinate only.
* §6 `no_continuous_monoid`: with three or more rays, no continuous associative operation has `0` as identity.
* §7 `flatClosed_iff`: every flat polynomial equation is solvable iff the group of signs is divisible.
  `prufer_flatClosed`: the Prüfer 3-group is such a group.  `not_flatClosed_zmod`: no `ZMod N`, `N ≥ 2`, is.
* §8 `eight_zeros`: `10 + 19x + 19x² + 10x³` has exactly eight nonzero flat zeros on the tripod.
  `not_zeroConjecture`: so the conjectured maximum `(N − 1) n` is false for `N = 3`.
-/
import Mathlib

open Finset hiding mk

set_option linter.unusedSectionVars false

namespace Beyond

/-! ## §1  Hedgehogs and combination -/

/-- A hedgehog number: `0`, or a ray `s : S` and a magnitude `m > 0`. -/
inductive H (S Γ : Type*) [Zero Γ] [LT Γ] : Type _
  | zero : H S Γ
  | mk (s : S) (m : Γ) (hm : 0 < m) : H S Γ

open H

section defs
variable {S Γ : Type*} [DecidableEq S] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem mk_eq {s t : S} {m n : Γ} (hm : 0 < m) (hn : 0 < n) (hs : s = t) (h : m = n) :
    (mk s m hm : H S Γ) = mk t n hn := by subst hs; subst h; rfl

/-- Combination: on one ray magnitudes add; on two rays the larger wins by the difference. -/
def cm : H S Γ → H S Γ → H S Γ
  | zero, b => b
  | mk s m hm, zero => mk s m hm
  | mk s m hm, mk t n hn =>
    if s = t then mk s (m + n) (add_pos hm hn)
    else if h : n < m then mk s (m - n) (sub_pos.mpr h)
    else if h' : m < n then mk t (n - m) (sub_pos.mpr h')
    else zero

@[simp] theorem cm_zero (x : H S Γ) : cm x zero = x := by cases x <;> rfl
@[simp] theorem zero_cm (x : H S Γ) : cm zero x = x := by cases x <;> rfl

theorem cm_same (s : S) {m n : Γ} (hm : 0 < m) (hn : 0 < n) :
    cm (mk s m hm) (mk s n hn) = mk s (m + n) (add_pos hm hn) := by simp [cm]

theorem cm_gt {s t : S} (h : s ≠ t) {m n : Γ} (hm : 0 < m) (hn : 0 < n) (hnm : n < m) :
    cm (mk s m hm) (mk t n hn) = mk s (m - n) (sub_pos.mpr hnm) := by simp [cm, h, hnm]

theorem cm_lt {s t : S} (h : s ≠ t) {m n : Γ} (hm : 0 < m) (hn : 0 < n) (hmn : m < n) :
    cm (mk s m hm) (mk t n hn) = mk t (n - m) (sub_pos.mpr hmn) := by
  simp [cm, h, hmn, not_lt.mpr hmn.le]

theorem cm_cancel {s t : S} (h : s ≠ t) {m : Γ} (hm : 0 < m) :
    cm (mk s m hm) (mk t m hm) = (zero : H S Γ) := by simp [cm, h]

/-- Two nonzero numbers combine to `0` exactly when they lie on different rays with equal magnitudes. -/
theorem cm_eq_zero_iff {s t : S} {m n : Γ} (hm : 0 < m) (hn : 0 < n) :
    cm (mk s m hm) (mk t n hn) = zero ↔ s ≠ t ∧ m = n := by
  constructor
  · intro h
    by_cases hst : s = t
    · subst hst; rw [cm_same] at h; cases h
    · refine ⟨hst, ?_⟩
      rcases lt_trichotomy m n with h1 | h1 | h1
      · rw [cm_lt hst hm hn h1] at h; cases h
      · exact h1
      · rw [cm_gt hst hm hn h1] at h; cases h
  · rintro ⟨h1, rfl⟩; exact cm_cancel h1 hm

theorem cm_self_eq_zero {x : H S Γ} (h : cm x x = zero) : x = zero := by
  cases x with
  | zero => rfl
  | mk s m hm => exact absurd rfl ((cm_eq_zero_iff hm hm).mp h).1

end defs

/-- `S` has at least three elements: any one of them has two others, different from each other. -/
def Three (S : Type*) : Prop := ∀ s : S, ∃ t u : S, t ≠ s ∧ u ≠ s ∧ t ≠ u

theorem three_zmod3 : Three (ZMod 3) := by
  intro s
  refine ⟨s + 1, s + 2, ?_, ?_, ?_⟩ <;> revert s <;> decide

/-! ## §2  The largest associative quotient -/

section quotient
variable {S Γ : Type*} [DecidableEq S] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The subgroup `2Γ`. -/
def twoΓ (Γ : Type*) [AddCommGroup Γ] : AddSubgroup Γ := (zsmulAddGroupHom (2 : ℤ)).range

/-- The class of the magnitude in `Γ / 2Γ`; for `Γ = ℤ` this is parity. -/
def cls : H S Γ → Γ ⧸ twoΓ Γ
  | zero => 0
  | mk _ m _ => (m : Γ ⧸ twoΓ Γ)

/-- **Parity is additive**: the class of the magnitude modulo `2Γ` turns combination into addition. -/
theorem cls_cm (x y : H S Γ) : cls (cm x y) = cls x + cls y := by
  cases x with
  | zero => simp [cls]
  | mk s m hm =>
    cases y with
    | zero => simp [cls]
    | mk t n hn =>
      by_cases hst : s = t
      · subst hst; rw [cm_same]; rfl
      · rcases lt_trichotomy m n with h | h | h
        · rw [cm_lt hst hm hn h]
          show ((n - m : Γ) : Γ ⧸ twoΓ Γ) = ((m + n : Γ) : Γ ⧸ twoΓ Γ)
          rw [QuotientAddGroup.eq]
          exact ⟨m, by simp only [zsmulAddGroupHom_apply, two_zsmul]; abel⟩
        · subst h
          rw [cm_cancel hst hm]
          show (0 : Γ ⧸ twoΓ Γ) = ((m + m : Γ) : Γ ⧸ twoΓ Γ)
          rw [eq_comm, QuotientAddGroup.eq_zero_iff]
          exact ⟨m, by simp only [zsmulAddGroupHom_apply, two_zsmul]⟩
        · rw [cm_gt hst hm hn h]
          show ((m - n : Γ) : Γ ⧸ twoΓ Γ) = ((m + n : Γ) : Γ ⧸ twoΓ Γ)
          rw [QuotientAddGroup.eq]
          exact ⟨n, by simp only [zsmulAddGroupHom_apply, two_zsmul]; abel⟩

variable {M : Type*} [Semigroup M] {f : H S Γ → M}

theorem shom_sign (hS : Three S) (hf : ∀ x y, f (cm x y) = f x * f y) (m : Γ) (hm : 0 < m) (s t : S) :
    f (mk s m hm) = f (mk t m hm) := by
  have key : ∀ a b c : S, a ≠ b → b ≠ c → a ≠ c → f (mk a m hm) = f (mk c m hm) := by
    intro a b c hab hbc _
    calc f (mk a m hm) = f (mk a m hm) * f zero := by rw [← hf, cm_zero]
      _ = f (mk a m hm) * (f (mk b m hm) * f (mk c m hm)) := by rw [← hf (mk b m hm), cm_cancel hbc hm]
      _ = f (cm (mk a m hm) (mk b m hm)) * f (mk c m hm) := by rw [hf, mul_assoc]
      _ = f (mk c m hm) := by rw [cm_cancel hab hm, ← hf, zero_cm]
  by_cases hst : s = t
  · rw [hst]
  · obtain ⟨u, v, hu, hv, huv⟩ := hS s
    by_cases hut : u = t
    · subst hut; exact key s v u (Ne.symm hv) (Ne.symm huv) hst
    · exact key s u t (Ne.symm hu) hut hst

theorem shom_sq (hS : Three S) (hf : ∀ x y, f (cm x y) = f x * f y) (m : Γ) (hm : 0 < m) (s : S) :
    f (mk s m hm) * f (mk s m hm) = f zero := by
  obtain ⟨u, _, hu, _, _⟩ := hS s
  conv_lhs => rw [shom_sign hS hf m hm s u]
  rw [shom_sign hS hf m hm u s, ← shom_sign hS hf m hm u s, ← shom_sign hS hf m hm s u, ← hf,
    ← cm_cancel (Ne.symm hu) hm, hf, hf, shom_sign hS hf m hm s u]

theorem shom_step (hS : Three S) (hf : ∀ x y, f (cm x y) = f x * f y) (s : S) (n k : Γ) (hn : 0 < n)
    (hk : 0 < k) : f (mk s (n + (k + k)) (add_pos hn (add_pos hk hk))) = f (mk s n hn) := by
  rw [← cm_same s hn (add_pos hk hk), hf, ← cm_same s hk hk, hf, shom_sq hS hf, ← hf, cm_zero]

/-- **The largest associative quotient.** With at least three rays, every map from `(H S Γ, cm)` to a semigroup
that turns combination into the product depends only on the magnitude modulo `2Γ`. -/
theorem semigroup_hom_factors (hS : Three S) (hf : ∀ x y, f (cm x y) = f x * f y) (x y : H S Γ)
    (h : cls x = cls y) : f x = f y := by
  have up : ∀ (s t : S) (m n k : Γ) (hm : 0 < m) (hn : 0 < n), 0 < k → m = n + (k + k) →
      f (mk s m hm) = f (mk t n hn) := by
    intro s t m n k hm hn hk e
    subst e
    rw [shom_step hS hf s n k hn hk, shom_sign hS hf n hn s t]
  have zer : ∀ (s : S) (m : Γ) (hm : 0 < m), ((m : Γ) : Γ ⧸ twoΓ Γ) = 0 → f (mk s m hm) = f zero := by
    intro s m hm e
    obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff m).mp e
    simp only [zsmulAddGroupHom_apply, two_zsmul] at hk
    have hk0 : 0 < k := by
      by_contra hc
      have : k + k ≤ 0 := add_nonpos (not_lt.mp hc) (not_lt.mp hc)
      rw [hk] at this; exact absurd hm (not_lt.mpr this)
    subst hk
    rw [← cm_same s hk0 hk0, hf, shom_sq hS hf]
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | mk t n hn => exact (zer t n hn h.symm).symm
  | mk s m hm =>
    cases y with
    | zero => exact zer s m hm h
    | mk t n hn =>
      obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp (show ((m : Γ) : Γ ⧸ twoΓ Γ) = (n : Γ) from h)
      simp only [zsmulAddGroupHom_apply, two_zsmul] at hk
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · refine up s t m n (-k) hm hn (neg_pos.mpr hk0) ?_
        have : n = m + (k + k) := by rw [hk]; abel
        rw [this]; abel
      · subst hk0
        have : m = n := by
          have h0 : -m + n = 0 := by rw [← hk]; abel
          exact neg_add_eq_zero.mp h0
        subst this; exact shom_sign hS hf m hm s t
      · refine (up t s n m k hn hm hk0 ?_).symm
        rw [hk]; abel

end quotient

/-- **Real magnitudes**: every map from combination to a semigroup is constant. -/
theorem real_semigroup_hom_const {S M : Type*} [DecidableEq S] [Semigroup M] (hS : Three S) {f : H S ℝ → M}
    (hf : ∀ x y, f (cm x y) = f x * f y) (x : H S ℝ) : f x = f zero := by
  refine semigroup_hom_factors hS hf x zero ?_
  cases x with
  | zero => rfl
  | mk s m hm => exact (QuotientAddGroup.eq_zero_iff m).mpr ⟨m / 2, by simp only [zsmulAddGroupHom_apply, two_zsmul]; ring⟩

/-- **Whole-number magnitudes**: parity is a homomorphism to a group that is not constant. -/
theorem parity_nontrivial : cls (mk (0 : ZMod 3) (1 : ℤ) one_pos) ≠ cls (zero : H (ZMod 3) ℤ) := by
  intro h
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff (1 : ℤ)).mp h
  simp only [zsmulAddGroupHom_apply, smul_eq_mul] at hk
  omega

/-! ## §3  Maps that preserve combination -/

/-- An additive function on the positive reals with positive values is linear. -/
theorem additive_linear (h : ℝ → ℝ) (hpos : ∀ x, 0 < x → 0 < h x)
    (hadd : ∀ x y, 0 < x → 0 < y → h (x + y) = h x + h y) : ∀ x, 0 < x → h x = h 1 * x := by
  have mono : ∀ x y, 0 < x → x < y → h x < h y := by
    intro x y hx hxy
    have := hadd x (y - x) hx (sub_pos.mpr hxy)
    rw [add_sub_cancel] at this
    linarith [hpos (y - x) (sub_pos.mpr hxy)]
  have nat : ∀ (n : ℕ) (x : ℝ), 0 < x → h ((n + 1 : ℕ) * x) = (n + 1 : ℕ) * h x := by
    intro n x hx
    induction n with
    | zero => simp
    | succ n ih =>
      have : ((n + 1 + 1 : ℕ) : ℝ) * x = ((n + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
      rw [this, hadd _ _ (by positivity) hx, ih]; push_cast; ring
  have rat : ∀ q : ℚ, 0 < q → h (q : ℝ) = h 1 * q := by
    intro q hq
    obtain ⟨d, hd⟩ : ∃ d, q.den = d + 1 := ⟨q.den - 1, by have := q.pos; omega⟩
    obtain ⟨p, hp⟩ : ∃ p : ℕ, q.num = ((p + 1 : ℕ) : ℤ) :=
      ⟨(q.num - 1).toNat, by have := Rat.num_pos.mpr hq; push_cast; omega⟩
    have e : ((d + 1 : ℕ) : ℝ) * (q : ℝ) = ((p + 1 : ℕ) : ℝ) * 1 := by
      have h1 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
      rw [h1, hd, hp]; push_cast; field_simp
    have h2 := nat d q (by exact_mod_cast hq)
    rw [e, nat p 1 one_pos] at h2
    have hd0 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : ((d + 1 : ℕ) : ℝ) * h (q : ℝ) = ((d + 1 : ℕ) : ℝ) * (h 1 * q) := by
      rw [← h2]; linear_combination (-(h 1)) * e
    exact mul_left_cancel₀ hd0 this
  intro x hx
  have h1 := hpos 1 one_pos
  rcases lt_trichotomy (h x) (h 1 * x) with hl | he | hg
  · exfalso
    have : h x / h 1 < x := by rw [div_lt_iff₀ h1]; linarith
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn this
    have hq : (0 : ℝ) < q := lt_trans (div_pos (hpos x hx) h1) q1
    have := mono q x hq q2
    rw [rat q (by exact_mod_cast hq)] at this
    rw [div_lt_iff₀ h1] at q1; linarith
  · exact he
  · exfalso
    have : x < h x / h 1 := by rw [lt_div_iff₀ h1]; linarith
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn this
    have hq : (0 : ℝ) < q := lt_trans hx q1
    have := mono x q hx q1
    rw [rat q (by exact_mod_cast hq)] at this
    rw [lt_div_iff₀ h1] at q2; linarith

section homs
variable {S S' : Type*} [DecidableEq S] [DecidableEq S'] {f : H S ℝ → H S' ℝ}

theorem hom_zero (hf : ∀ x y, f (cm x y) = cm (f x) (f y)) : f zero = zero := by
  have h : f zero = cm (f zero) (f zero) := by conv_lhs => rw [← cm_zero (zero : H S ℝ), hf]
  cases e : f zero with
  | zero => rfl
  | mk s m hm =>
    rw [e, cm_same] at h
    injection h with _ h2
    exact absurd h2 (by linarith)

/-- If `f` kills one nonzero number, it kills everything. -/
theorem hom_kill (hS : Three S) (hf : ∀ x y, f (cm x y) = cm (f x) (f y)) {s : S} {a : ℝ} (ha : 0 < a)
    (h0 : f (mk s a ha) = zero) : ∀ x, f x = zero := by
  have small : ∀ b, (hb : 0 < b) → b < a → ∀ t, f (mk t b hb) = zero := by
    have other : ∀ b, (hb : 0 < b) → b < a → ∀ t, t ≠ s → f (mk t b hb) = zero := by
      intro b hb hba t hts
      obtain ⟨u, hus, hut⟩ : ∃ u, u ≠ s ∧ u ≠ t := by
        obtain ⟨u, v, hu, hv, huv⟩ := hS s
        by_cases h : u = t
        · exact ⟨v, hv, fun e => huv (h.trans e.symm)⟩
        · exact ⟨u, hu, h⟩
      have e1 := hf (mk s a ha) (mk t b hb)
      have e2 := hf (mk s a ha) (mk u b hb)
      rw [cm_gt (Ne.symm hts) ha hb hba, h0, zero_cm] at e1
      rw [cm_gt (Ne.symm hus) ha hb hba, h0, zero_cm] at e2
      have e3 := hf (mk t b hb) (mk u b hb)
      rw [cm_cancel (Ne.symm hut) hb, hom_zero hf, ← e2, e1] at e3
      exact cm_self_eq_zero e3.symm
    intro b hb hba t
    by_cases hts : t = s
    · subst hts
      obtain ⟨u, _, hu, _, _⟩ := hS t
      have e1 := hf (mk t a ha) (mk u (a - b) (sub_pos.mpr hba))
      rw [cm_gt (Ne.symm hu) ha _ (by linarith), h0, zero_cm, other _ _ (by linarith) u hu] at e1
      rw [← e1]; exact congrArg f (mk_eq _ _ rfl (by ring))
    · exact other b hb hba t hts
  have big : ∀ k : ℕ, ∀ b, (hb : 0 < b) → b < 2 ^ k * a → ∀ t, f (mk t b hb) = zero := by
    intro k
    induction k with
    | zero => intro b hb hba t; exact small b hb (by simpa using hba) t
    | succ k ih =>
      intro b hb hba t
      have hb2 : 0 < b / 2 := by linarith
      have e := hf (mk t (b / 2) hb2) (mk t (b / 2) hb2)
      rw [cm_same, ih (b / 2) hb2 (by rw [pow_succ] at hba; linarith) t, zero_cm] at e
      rw [← e]; exact congrArg f (mk_eq _ _ rfl (by ring))
  intro x
  cases x with
  | zero => exact hom_zero hf
  | mk t b hb =>
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b / a) (by norm_num : (1 : ℝ) < 2)
    exact big k b hb (by rwa [div_lt_iff₀ ha] at hk) t

/-- One subtraction, seen through `f`: the image of the larger number keeps its ray and wins. -/
theorem hom_step (hS : Three S) (hf : ∀ x y, f (cm x y) = cm (f x) (f y))
    (hne : ∀ s m hm, f (mk s m hm) ≠ zero) {s t : S} (hst : s ≠ t) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b < a) {σ ρ : S'} {p h : ℝ} (hp : 0 < p) (hh : 0 < h) (e1 : f (mk s a ha) = mk σ p hp)
    (e2 : f (mk t b hb) = mk ρ h hh) :
    σ ≠ ρ ∧ ∃ hph : h < p, f (mk s (a - b) (sub_pos.mpr hba)) = mk σ (p - h) (sub_pos.mpr hph) := by
  obtain ⟨u, hus, hut⟩ : ∃ u, u ≠ s ∧ u ≠ t := by
    obtain ⟨u, v, hu, hv, huv⟩ := hS s
    by_cases h : u = t
    · exact ⟨v, hv, fun e => huv (h.trans e.symm)⟩
    · exact ⟨u, hu, h⟩
  obtain ⟨ρ', h', hh', e3⟩ : ∃ ρ' h', ∃ hh' : 0 < h', f (mk u b hb) = mk ρ' h' hh' := by
    cases e : f (mk u b hb) with
    | zero => exact absurd e (hne u b hb)
    | mk ρ' h' hh' => exact ⟨ρ', h', hh', rfl⟩
  have c1 := hf (mk t b hb) (mk u b hb)
  rw [cm_cancel (Ne.symm hut) hb, hom_zero hf, e2, e3] at c1
  obtain ⟨hρ, rfl⟩ := (cm_eq_zero_iff hh hh').mp c1.symm
  have d1 := hf (mk s a ha) (mk t b hb)
  have d2 := hf (mk s a ha) (mk u b hb)
  rw [cm_gt hst ha hb hba, e1, e2] at d1
  rw [cm_gt (Ne.symm hus) ha hb hba, e1, e3] at d2
  have dd : cm (mk σ p hp) (mk ρ h hh) = cm (mk σ p hp) (mk ρ' h hh') := d1.symm.trans d2
  have nz : cm (mk σ p hp) (mk ρ h hh) ≠ zero := by rw [← d1]; exact hne _ _ _
  have n1 : σ ≠ ρ := by
    rintro rfl
    rw [cm_same] at dd
    rcases lt_trichotomy p h with l | l | l
    · rw [cm_lt hρ hp hh' l] at dd; injection dd with q; exact hρ q
    · subst l; rw [cm_cancel hρ hp] at dd; cases dd
    · rw [cm_gt hρ hp hh' l] at dd; injection dd with _ q; linarith
  have n2 : σ ≠ ρ' := by
    rintro rfl
    rw [cm_same] at dd
    rcases lt_trichotomy p h with l | l | l
    · rw [cm_lt n1 hp hh l] at dd; injection dd with q; exact hρ q
    · subst l; rw [cm_cancel n1 hp] at dd; cases dd
    · rw [cm_gt n1 hp hh l] at dd; injection dd with _ q; linarith
  refine ⟨n1, ?_⟩
  rcases lt_trichotomy p h with l | l | l
  · rw [cm_lt n1 hp hh l, cm_lt n2 hp hh' l] at dd; injection dd with q; exact absurd q hρ
  · subst l; exact absurd (cm_cancel n1 hp) nz
  · exact ⟨l, by rw [d1, cm_gt n1 hp hh l]⟩

/-- **Maps preserving combination.** From three or more rays, such a map is zero, or it relabels the rays
injectively and multiplies every magnitude by one constant.  No continuity is assumed. -/
theorem hom_classify [Nonempty S] (hS : Three S) (hf : ∀ x y, f (cm x y) = cm (f x) (f y)) :
    (∀ x, f x = zero) ∨ ∃ π : S → S', Function.Injective π ∧ ∃ c : ℝ, ∃ hc : 0 < c,
      ∀ s m (hm : 0 < m), f (mk s m hm) = mk (π s) (c * m) (mul_pos hc hm) := by
  by_cases hz : ∃ s a, ∃ ha : 0 < a, f (mk s a ha) = zero
  · obtain ⟨s, a, ha, h0⟩ := hz; exact Or.inl (hom_kill hS hf ha h0)
  right
  have hne : ∀ s m hm, f (mk s m hm) ≠ zero := fun s m hm h => hz ⟨s, m, hm, h⟩
  have ex : ∀ s m, ∃ σ : S', ∃ p : ℝ, 0 < p ∧ ∀ hm : 0 < m, ∃ hp : 0 < p, f (mk s m hm) = mk σ p hp := by
    intro s m
    by_cases hm : 0 < m
    · cases e : f (mk s m hm) with
      | zero => exact absurd e (hne s m hm)
      | mk σ p hp => exact ⟨σ, p, hp, fun _ => ⟨hp, e⟩⟩
    · cases e : f (mk s 1 one_pos) with
      | zero => exact absurd e (hne s 1 one_pos)
      | mk σ p hp => exact ⟨σ, 1, one_pos, fun h => absurd h hm⟩
  choose sg mg hmg hval using ex
  have val : ∀ s m (hm : 0 < m), f (mk s m hm) = mk (sg s m) (mg s m) (hmg s m) := fun s m hm => (hval s m hm).2
  have step : ∀ s t, s ≠ t → ∀ a b, 0 < b → b < a →
      sg s a ≠ sg t b ∧ sg s (a - b) = sg s a ∧ mg s (a - b) = mg s a - mg t b := by
    intro s t hst a b hb hba
    have ha := hb.trans hba
    obtain ⟨n1, l, e⟩ := hom_step hS hf hne hst ha hb hba (hmg s a) (hmg t b) (val s a ha) (val t b hb)
    rw [val s (a - b) (sub_pos.mpr hba)] at e
    injection e with q1 q2
    exact ⟨n1, q1, q2⟩
  have sgc : ∀ s a c, 0 < c → c < a → sg s c = sg s a := by
    intro s a c hc hca
    obtain ⟨t, _, ht, _, _⟩ := hS s
    have := (step s t (Ne.symm ht) a (a - c) (by linarith) (by linarith)).2.1
    rwa [sub_sub_cancel] at this
  have sg1 : ∀ s m, 0 < m → sg s m = sg s 1 := by
    intro s m hm
    rw [sgc s (m + 1) m hm (by linarith), sgc s (m + 1) 1 one_pos (by linarith)]
  have mgs : ∀ s t m, 0 < m → mg s m = mg t m := by
    intro s t m hm
    by_cases hst : s = t
    · rw [hst]
    · have := hf (mk s m hm) (mk t m hm)
      rw [cm_cancel hst hm, hom_zero hf, val s m hm, val t m hm] at this
      exact ((cm_eq_zero_iff _ _).mp this.symm).2
  obtain ⟨s0⟩ := ‹Nonempty S›
  have lin := additive_linear (mg s0) (fun x _ => hmg s0 x) (by
    intro x y hx hy
    obtain ⟨t, _, ht, _, _⟩ := hS s0
    have := (step s0 t (Ne.symm ht) (x + y) y hy (by linarith)).2.2
    rw [add_sub_cancel_right, mgs t s0 y hy] at this
    linarith)
  refine ⟨fun s => sg s 1, ?_, mg s0 1, hmg s0 1, ?_⟩
  · intro s t h
    by_contra hst
    have := (step s t hst 2 1 one_pos (by norm_num)).1
    rw [sg1 s 2 (by norm_num)] at this
    exact this h
  · intro s m hm
    rw [val s m hm]
    exact mk_eq _ _ (sg1 s m hm) (by rw [mgs s s0 m hm, lin m hm])

/-- The converse: every injective relabelling with a rescaling preserves combination. -/
theorem relabel_hom {π : S → S'} (hπ : Function.Injective π) {c : ℝ} (hc : 0 < c) :
    ∃ g : H S ℝ → H S' ℝ, (∀ s m (hm : 0 < m), g (mk s m hm) = mk (π s) (c * m) (mul_pos hc hm)) ∧
      ∀ x y, g (cm x y) = cm (g x) (g y) := by
  refine ⟨fun x => match x with
    | zero => zero
    | mk s m hm => mk (π s) (c * m) (mul_pos hc hm), fun _ _ _ => rfl, ?_⟩
  intro x y
  cases x with
  | zero => simp
  | mk s m hm =>
    cases y with
    | zero => simp
    | mk t n hn =>
      by_cases hst : s = t
      · subst hst; rw [cm_same]; dsimp only; rw [cm_same]; exact mk_eq _ _ rfl (by ring)
      · have h' : π s ≠ π t := fun h => hst (hπ h)
        rcases lt_trichotomy m n with h | h | h
        · rw [cm_lt hst hm hn h]; dsimp only
          rw [cm_lt h' _ _ (mul_lt_mul_of_pos_left h hc)]; exact mk_eq _ _ rfl (by ring)
        · subst h; rw [cm_cancel hst hm]; dsimp only; rw [cm_cancel h']
        · rw [cm_gt hst hm hn h]; dsimp only
          rw [cm_gt h' _ _ (mul_lt_mul_of_pos_left h hc)]; exact mk_eq _ _ rfl (by ring)

end homs

/-! ## §4  Multiplications, and maps preserving both operations -/

/-- **Every multiplication.** Let `μ` distribute over combination on both sides and not vanish identically.
Then `μ` is a sign table `L`, injective in each variable (a Latin square, for finitely many rays), together with
one scale `k`.  Associativity is not assumed. -/
theorem mul_classify {S : Type*} [DecidableEq S] [Nonempty S] (hS : Three S) (μ : H S ℝ → H S ℝ → H S ℝ)
    (hl : ∀ a x y, μ a (cm x y) = cm (μ a x) (μ a y)) (hr : ∀ a x y, μ (cm x y) a = cm (μ x a) (μ y a))
    (hne : ∃ a b, μ a b ≠ zero) :
    ∃ L : S → S → S, (∀ s, Function.Injective (L s)) ∧ (∀ t, Function.Injective fun s => L s t) ∧
      ∃ k : ℝ, ∃ hk : 0 < k, ∀ s t m n (hm : 0 < m) (hn : 0 < n),
        μ (mk s m hm) (mk t n hn) = mk (L s t) (k * m * n) (mul_pos (mul_pos hk hm) hn) := by
  obtain ⟨a, b, hab⟩ := hne
  have A : ∀ x, (∃ y, μ x y ≠ zero) → ∃ π : S → S, Function.Injective π ∧ ∃ c : ℝ, ∃ hc : 0 < c,
      ∀ s m (hm : 0 < m), μ x (mk s m hm) = mk (π s) (c * m) (mul_pos hc hm) := by
    rintro x ⟨y, hy⟩
    rcases hom_classify hS (hl x) with h | h
    · exact absurd (h y) hy
    · exact h
  have B : ∀ y, (∃ x, μ x y ≠ zero) → ∃ π : S → S, Function.Injective π ∧ ∃ c : ℝ, ∃ hc : 0 < c,
      ∀ s m (hm : 0 < m), μ (mk s m hm) y = mk (π s) (c * m) (mul_pos hc hm) := by
    rintro y ⟨x, hx⟩
    rcases hom_classify (f := fun x => μ x y) hS (hr y) with h | h
    · exact absurd (h x) hx
    · exact h
  have nzA : ∀ t n (hn : 0 < n), μ a (mk t n hn) ≠ zero := by
    intro t n hn
    obtain ⟨π, _, c, hc, h⟩ := A a ⟨b, hab⟩
    rw [h]; exact fun h => by cases h
  have nz : ∀ s m (hm : 0 < m) t n (hn : 0 < n), μ (mk s m hm) (mk t n hn) ≠ zero := by
    intro s m hm t n hn
    obtain ⟨π, _, c, hc, h⟩ := B (mk t n hn) ⟨a, nzA t n hn⟩
    rw [h]; exact fun h => by cases h
  obtain ⟨t0⟩ := ‹Nonempty S›
  have A' : ∀ s, ∀ m : {m : ℝ // 0 < m}, ∃ π : S → S, Function.Injective π ∧ ∃ c : ℝ, ∃ hc : 0 < c,
      ∀ t n (hn : 0 < n), μ (mk s m.1 m.2) (mk t n hn) = mk (π t) (c * n) (mul_pos hc hn) :=
    fun s m => A _ ⟨mk t0 1 one_pos, nz s m.1 m.2 t0 1 one_pos⟩
  have B' : ∀ t, ∀ n : {n : ℝ // 0 < n}, ∃ π : S → S, Function.Injective π ∧ ∃ c : ℝ, ∃ hc : 0 < c,
      ∀ s m (hm : 0 < m), μ (mk s m hm) (mk t n.1 n.2) = mk (π s) (c * m) (mul_pos hc hm) :=
    fun t n => B _ ⟨mk t0 1 one_pos, nz t0 1 one_pos t n.1 n.2⟩
  choose P Pinj c hc hP using A'
  choose Q Qinj d hd hQ using B'
  have both : ∀ s t (m n : {m : ℝ // 0 < m}), P s m t = Q t n s ∧ c s m * n = d t n * m := by
    intro s t m n
    have := (hP s m t n.1 n.2).symm.trans (hQ t n s m.1 m.2)
    injection this with q1 q2
    exact ⟨q1, q2⟩
  let u : {m : ℝ // 0 < m} := ⟨1, one_pos⟩
  refine ⟨fun s t => P s u t, fun s => Pinj s u, ?_, d t0 u, hd t0 u, ?_⟩
  · intro t s s' h
    have h1 := (both s t u u).1
    have h2 := (both s' t u u).1
    exact Qinj t u (h1.symm.trans (h.trans h2))
  · intro s t m n hm hn
    rw [hP s ⟨m, hm⟩ t n hn]
    refine mk_eq _ _ ((both s t ⟨m, hm⟩ u).1.trans (both s t u u).1.symm) ?_
    have := (both s t0 ⟨m, hm⟩ u).2
    simp only [u, mul_one] at this
    rw [this]

section both
variable {A B : Type*} [DecidableEq A] [DecidableEq B] [AddCommGroup A] [AddCommGroup B]

/-- Fusion for an abelian group of signs: signs add, magnitudes multiply. -/
def fu : H A ℝ → H A ℝ → H A ℝ
  | zero, _ => zero
  | mk _ _ _, zero => zero
  | mk s m hm, mk t n hn => mk (s + t) (m * n) (mul_pos hm hn)

/-- **Maps preserving both operations** are exactly the injective homomorphisms of the sign groups, with the
magnitudes untouched.  In particular the symmetries of the hedgehog of any sign group with at least three elements
are the automorphisms of that group (for the Prüfer 3-group: the 3-adic units). -/
theorem ring_hom_classify (hA : Three A) {f : H A ℝ → H B ℝ} (hf : ∀ x y, f (cm x y) = cm (f x) (f y))
    (hg : ∀ x y, f (fu x y) = fu (f x) (f y)) (hne : ∃ x, f x ≠ zero) :
    ∃ π : A →+ B, Function.Injective π ∧ ∀ s m (hm : 0 < m), f (mk s m hm) = mk (π s) m hm := by
  rcases hom_classify hA hf with h | ⟨π, hπ, c, hc, h⟩
  · obtain ⟨x, hx⟩ := hne; exact absurd (h x) hx
  have hc1 : c = 1 := by
    have := hg (mk 0 1 one_pos) (mk 0 1 one_pos)
    simp only [fu, h] at this
    injection this with _ q
    have hq : c * (1 - c) = 0 := by linarith
    rcases mul_eq_zero.mp hq with h0 | h0
    · exact absurd h0 hc.ne'
    · linarith
  have hadd : ∀ s t, π (s + t) = π s + π t := by
    intro s t
    have := hg (mk s 1 one_pos) (mk t 1 one_pos)
    simp only [fu, h] at this
    injection this
  exact ⟨AddMonoidHom.mk' π hadd, hπ, fun s m hm => by
    rw [h]; exact mk_eq _ _ rfl (by rw [hc1, one_mul])⟩

end both

/-! ## §5  Several variables -/

/-- **One coordinate at a time.** A map of pairs that preserves combination coordinatewise depends on only one of
the two coordinates.  So the matrices over the hedgehog have at most one nonzero entry in each row. -/
theorem hom_prod {S S' : Type*} [DecidableEq S] [DecidableEq S'] [Nonempty S] (hS : Three S)
    (f : H S ℝ → H S ℝ → H S' ℝ) (hf : ∀ x x' y y', f (cm x x') (cm y y') = cm (f x y) (f x' y')) :
    (∀ x y, f x y = f x zero) ∨ ∀ x y, f x y = f zero y := by
  have split : ∀ x y, f x y = cm (f x zero) (f zero y) := by
    intro x y; have := hf x zero zero y; rwa [cm_zero, zero_cm] at this
  have h1 : ∀ x x', f (cm x x') zero = cm (f x zero) (f x' zero) := by
    intro x x'; have := hf x x' zero zero; rwa [cm_zero] at this
  have h2 : ∀ y y', f zero (cm y y') = cm (f zero y) (f zero y') := by
    intro y y'; have := hf zero zero y y'; rwa [cm_zero] at this
  rcases hom_classify (f := fun x => f x zero) hS h1 with k1 | ⟨π, hπ, c, hc, k1⟩
  · right; intro x y
    rw [split x y, k1 x, zero_cm]
  rcases hom_classify (f := fun y => f zero y) hS h2 with k2 | ⟨ρ, hρ, d, hd, k2⟩
  · left; intro x y
    rw [split x y, k2 y, cm_zero]
  exfalso
  obtain ⟨t⟩ := ‹Nonempty S›
  obtain ⟨s, s', hs, hs', hss⟩ : ∃ s s' : S, π s ≠ ρ t ∧ π s' ≠ ρ t ∧ s ≠ s' := by
    by_cases h : ∃ r, π r = ρ t
    · obtain ⟨r, hr⟩ := h
      obtain ⟨u, v, hu, hv, huv⟩ := hS r
      exact ⟨u, v, fun e => hu (hπ (e.trans hr.symm)), fun e => hv (hπ (e.trans hr.symm)), huv⟩
    · obtain ⟨u, v, _, _, huv⟩ := hS t
      exact ⟨u, v, fun e => h ⟨u, e⟩, fun e => h ⟨v, e⟩, huv⟩
  have pc : 0 < 1 / c := by positivity
  have pd : 0 < 1 / d := by positivity
  have c1 : c * (1 / c) = 1 := by field_simp
  have d1 : d * (1 / d) = 1 := by field_simp
  have e1 : f (mk s (1 / c) pc) zero = mk (π s) 1 one_pos := (k1 s _ pc).trans (mk_eq _ _ rfl c1)
  have e1' : f (mk s' (1 / c) pc) zero = mk (π s') 1 one_pos := (k1 s' _ pc).trans (mk_eq _ _ rfl c1)
  have e2 : f zero (mk t (1 / d) pd) = mk (ρ t) 1 one_pos := (k2 t _ pd).trans (mk_eq _ _ rfl d1)
  have key := hf (mk s (1 / c) pc) (mk s' (1 / c) pc) zero (mk t (1 / d) pd)
  rw [cm_cancel hss pc, zero_cm, e2, e1, split (mk s' (1 / c) pc), e1', e2, cm_cancel hs' one_pos, cm_zero] at key
  injection key with q
  exact hs q.symm

/-! ## §6  No continuous associative addition -/

/-- The hedgehog as a subspace of `ℝ^S`: vectors with at most one nonzero coordinate, which is positive.
For finitely many rays this is the hedgehog topology. -/
def Spider (S : Type*) [DecidableEq S] : Type _ := {v : S → ℝ // ∃ s r, 0 ≤ r ∧ v = Pi.single s r}

section topology
variable {S : Type*} [Fintype S] [DecidableEq S]

instance : TopologicalSpace (Spider S) := inferInstanceAs (TopologicalSpace (Subtype _))

/-- The point at distance `max 0 t` along the ray `s`. -/
noncomputable def pt (s : S) (t : ℝ) : Spider S := ⟨Pi.single s (max 0 t), s, _, le_max_left _ _, rfl⟩

/-- Signed distance: positive on the ray `a`, negative on every other ray, `0` only at the centre. -/
def ψ (a : S) (x : Spider S) : ℝ := 2 * x.1 a - ∑ s, x.1 s

theorem continuous_pt (s : S) : Continuous (pt s) := by
  have h : Continuous fun t : ℝ => (Pi.single s (max 0 t) : S → ℝ) :=
    (continuous_single s).comp (continuous_const.max continuous_id)
  exact h.subtype_mk _

theorem continuous_ψ (a : S) : Continuous (ψ a) := by
  unfold ψ
  exact (continuous_const.mul ((continuous_apply a).comp continuous_subtype_val)).sub
    (continuous_finsetSum _ fun s _ => (continuous_apply s).comp continuous_subtype_val)

theorem ψ_same (a : S) (t : ℝ) : ψ a (pt a t) = max 0 t := by
  simp [ψ, pt]; ring

theorem ψ_other {a s : S} (h : s ≠ a) (t : ℝ) : ψ a (pt s t) = -max 0 t := by
  simp [ψ, pt, Ne.symm h]

theorem exists_pt (x : Spider S) : ∃ s r, 0 ≤ r ∧ x = pt s r := by
  obtain ⟨v, s, r, hr, rfl⟩ := x
  exact ⟨s, r, hr, Subtype.ext (by simp [pt, max_eq_right hr])⟩

theorem pt_zero (s t : S) : pt s 0 = pt t 0 := Subtype.ext (by simp [pt])

theorem eq_centre {a : S} {x : Spider S} (h : ψ a x = 0) : x = pt a 0 := by
  obtain ⟨s, r, hr, rfl⟩ := exists_pt x
  by_cases hs : s = a
  · subst hs; rw [ψ_same, max_eq_right hr] at h; rw [h]
  · rw [ψ_other hs, max_eq_right hr, neg_eq_zero] at h; rw [h]; exact pt_zero s a

theorem on_ray {a : S} {x : Spider S} (h : 0 < ψ a x) : x = pt a (ψ a x) := by
  obtain ⟨s, r, hr, rfl⟩ := exists_pt x
  by_cases hs : s = a
  · subst hs; rw [ψ_same, max_eq_right hr]
  · rw [ψ_other hs, max_eq_right hr] at h; linarith

theorem pt_inj {s t : S} {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (h : pt s r = pt t r') : s = t := by
  by_contra hst
  have h1 := congrArg (ψ s) h
  rw [ψ_same, ψ_other (Ne.symm hst), max_eq_right hr.le, max_eq_right hr'] at h1
  linarith

/-- **No continuous associative addition.**  If there are at least three rays, no jointly continuous associative
operation on the hedgehog has the centre as a two-sided identity.  Neither commutativity nor any rule on the
single rays is assumed (compare Mirabelle's theorem, which assumes both). -/
theorem no_continuous_monoid (o : S) (hS : Three S) (μ : Spider S → Spider S → Spider S)
    (hc : Continuous fun p : Spider S × Spider S => μ p.1 p.2)
    (assoc : ∀ x y z, μ (μ x y) z = μ x (μ y z))
    (idl : ∀ x, μ (pt o 0) x = x) (idr : ∀ x, μ x (pt o 0) = x) : False := by
  -- two nonzero numbers with product 0
  obtain ⟨b, _, hb, _, _⟩ := hS o
  let γ : ℝ → Spider S := fun t => μ (pt o (1 - t)) (pt b t)
  have hγ : Continuous γ :=
    hc.comp (((continuous_pt o).comp (continuous_const.sub continuous_id)).prodMk (continuous_pt b))
  have g0 : ψ o (γ 0) = 1 := by
    show ψ o (μ (pt o (1 - 0)) (pt b 0)) = 1
    rw [pt_zero b o, idr, ψ_same]; norm_num
  have g1 : ψ o (γ 1) = -1 := by
    show ψ o (μ (pt o (1 - 1)) (pt b 1)) = -1
    rw [sub_self, idl, ψ_other hb]; norm_num
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ : (0 : ℝ) ∈ (fun t => ψ o (γ t)) '' Set.Icc 0 1 :=
    intermediate_value_Icc' zero_le_one ((continuous_ψ o).comp hγ).continuousOn (by
      show (0 : ℝ) ∈ Set.Icc (ψ o (γ 1)) (ψ o (γ 0)); rw [g0, g1]; constructor <;> norm_num)
  have ht' : ψ o (γ t) = 0 := ht
  have ht0' : 0 < t := lt_of_le_of_ne ht0 (by rintro rfl; rw [g0] at ht'; norm_num at ht')
  have uv : μ (pt o (1 - t)) (pt b t) = pt o 0 := eq_centre ht'
  -- multiplication by `v = pt b t` is injective
  set v := pt b t with hv
  have inj : ∀ x y, μ v x = μ v y → x = y := by
    intro x y h
    calc x = μ (μ (pt o (1 - t)) v) x := by rw [uv, idl]
      _ = μ (μ (pt o (1 - t)) v) y := by rw [assoc, h, ← assoc]
      _ = y := by rw [uv, idl]
  -- near 0 it maps three rays into the single ray `b`
  let g : S → ℝ → ℝ := fun s r => ψ b (μ v (pt s r))
  have hg : ∀ s, Continuous (g s) := fun s =>
    (continuous_ψ b).comp (hc.comp (continuous_const.prodMk (continuous_pt s)))
  have gz : ∀ s, g s 0 = t := by
    intro s
    show ψ b (μ v (pt s 0)) = t
    rw [pt_zero s o, idr, hv, ψ_same, max_eq_right ht0]
  have same : ∀ s s' r r', 0 < r → 0 ≤ r' → 0 < g s r → g s r = g s' r' → s = s' := by
    intro s s' r r' hr hr' hpos h
    refine pt_inj hr hr' (inj _ _ ?_)
    have e1 : μ v (pt s r) = pt b (g s r) := on_ray hpos
    have e2 : μ v (pt s' r') = pt b (g s' r') := on_ray (show 0 < g s' r' from h ▸ hpos)
    rw [e1, e2, h]
  obtain ⟨p, q, hp, hq, hpq⟩ := hS o
  have near : ∀ s, ∀ᶠ r in nhds (0 : ℝ), 0 < g s r := fun s =>
    (hg s).continuousAt.eventually (lt_mem_nhds (by rw [gz s]; exact ht0'))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((near o).and ((near p).and (near q)))
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have pos : 0 < g o ε ∧ 0 < g p ε ∧ 0 < g q ε :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; linarith)
  have ne : ∀ s, 0 < g s ε → g s ε ≠ t := by
    intro s hs h
    obtain ⟨u, _, hu, _, _⟩ := hS s
    exact hu (same s u ε 0 hε0 le_rfl hs (by rw [h, gz u])).symm
  have above : ∀ s s', s ≠ s' → 0 < g s ε → t < g s ε → g s ε ≤ g s' ε → False := by
    intro s s' hss hs h1 h2
    obtain ⟨r, ⟨hr0, _⟩, hr⟩ := intermediate_value_Icc hε0.le (hg s').continuousOn
      (show g s ε ∈ Set.Icc (g s' 0) (g s' ε) from ⟨by rw [gz s']; exact h1.le, h2⟩)
    exact hss (same s s' ε r hε0 hr0 hs hr.symm)
  have below : ∀ s s', s ≠ s' → 0 < g s ε → g s ε < t → g s' ε ≤ g s ε → False := by
    intro s s' hss hs h1 h2
    obtain ⟨r, ⟨hr0, _⟩, hr⟩ := intermediate_value_Icc' hε0.le (hg s').continuousOn
      (show g s ε ∈ Set.Icc (g s' ε) (g s' 0) from ⟨h2, by rw [gz s']; exact h1.le⟩)
    exact hss (same s s' ε r hε0 hr0 hs hr.symm)
  have pair : ∀ s s', s ≠ s' → 0 < g s ε → 0 < g s' ε → (t < g s ε ↔ t < g s' ε) → False := by
    intro s s' hss hs hs' h
    rcases lt_or_gt_of_ne (ne s hs) with l | l
    · have l' : g s' ε < t := lt_of_le_of_ne (not_lt.mp (fun c => absurd (h.mpr c) (not_lt.mpr l.le))) (ne s' hs')
      rcases le_total (g s ε) (g s' ε) with c | c
      · exact below s' s hss.symm hs' l' c
      · exact below s s' hss hs l c
    · have l' := h.mp l
      rcases le_total (g s ε) (g s' ε) with c | c
      · exact above s s' hss hs l c
      · exact above s' s hss.symm hs' l' c
  by_cases h1 : t < g o ε <;> by_cases h2 : t < g p ε <;> by_cases h3 : t < g q ε
  · exact pair o p hp.symm pos.1 pos.2.1 (by simp [h1, h2])
  · exact pair o p hp.symm pos.1 pos.2.1 (by simp [h1, h2])
  · exact pair o q hq.symm pos.1 pos.2.2 (by simp [h1, h3])
  · exact pair p q hpq pos.2.1 pos.2.2 (by simp [h2, h3])
  · exact pair p q hpq pos.2.1 pos.2.2 (by simp [h2, h3])
  · exact pair o q hq.symm pos.1 pos.2.2 (by simp [h1, h3])
  · exact pair o p hp.symm pos.1 pos.2.1 (by simp [h1, h2])
  · exact pair o p hp.symm pos.1 pos.2.1 (by simp [h1, h2])

end topology

/-! ## §7  Flat equations and divisible groups of signs -/

/-- The flat sum with ray totals `t` is `(σ, r)`: the ray `σ` is on top and leads the runner-up by exactly `r`.
For `r = 0` this says that the top is shared, so the flat sum is `0`. -/
def FlatIs {A : Type*} (t : A → ℝ) (σ : A) (r : ℝ) : Prop :=
  (∀ τ, τ ≠ σ → t τ + r ≤ t σ) ∧ ∃ τ, τ ≠ σ ∧ t τ + r = t σ

/-- The value is determined: two readings of the same totals agree. -/
theorem flatIs_unique {A : Type*} {t : A → ℝ} {σ σ' : A} {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : FlatIs t σ r) (h' : FlatIs t σ' r') : r = r' ∧ (0 < r → σ = σ') := by
  by_cases e : σ = σ'
  · subst e
    obtain ⟨τ, h1, h2⟩ := h.2
    obtain ⟨τ', h1', h2'⟩ := h'.2
    exact ⟨le_antisymm (by linarith [h.1 τ' h1']) (by linarith [h'.1 τ h1]), fun _ => rfl⟩
  · have a := h.1 σ' (Ne.symm e)
    have b := h'.1 σ e
    exact ⟨by linarith, fun c => by linarith⟩

section flat
variable {A : Type*} [AddCommGroup A] [DecidableEq A]

/-- The total on the ray `τ` of the flat polynomial with coefficients `(s j, a j)`, `j ≤ n`, at `x = (σ, m)`. -/
def total (n : ℕ) (s : ℕ → A) (a : ℕ → ℝ) (σ : A) (m : ℝ) (τ : A) : ℝ :=
  ∑ j ∈ range (n + 1), if s j + j • σ = τ then a j * m ^ j else 0

/-- Every flat polynomial equation of positive degree, with any right-hand side, has a solution. -/
def FlatClosed (A : Type*) [AddCommGroup A] [DecidableEq A] : Prop :=
  ∀ (n : ℕ) (s : ℕ → A) (a : ℕ → ℝ), 0 < n → (∀ j, 0 ≤ a j) → 0 < a n → ∀ (c : A) (r : ℝ), 0 ≤ r →
    ∃ σ m, 0 ≤ m ∧ FlatIs (total n s a σ m) c r

variable {n : ℕ} {s : ℕ → A} {a : ℕ → ℝ}

theorem total_nonneg (ha : ∀ j, 0 ≤ a j) (σ : A) {m : ℝ} (hm : 0 ≤ m) (τ : A) : 0 ≤ total n s a σ m τ :=
  sum_nonneg fun j _ => by split_ifs; exacts [mul_nonneg (ha j) (pow_nonneg hm j), le_rfl]

theorem continuous_total (σ τ : A) : Continuous fun m => total n s a σ m τ := by
  unfold total
  refine continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact continuous_const.mul (continuous_pow j)
  · exact continuous_const

theorem total_le (ha : ∀ j, 0 ≤ a j) {σ τ : A} (h : s n + n • σ ≠ τ) {m : ℝ} (hm : 0 ≤ m) :
    total n s a σ m τ ≤ ∑ j ∈ range n, a j * m ^ j := by
  unfold total
  rw [sum_range_succ, if_neg h, add_zero]
  exact sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, mul_nonneg (ha j) (pow_nonneg hm j)]

theorem le_total (ha : ∀ j, 0 ≤ a j) {σ τ : A} (h : s n + n • σ = τ) {m : ℝ} (hm : 0 ≤ m) :
    a n * m ^ n ≤ total n s a σ m τ := by
  unfold total
  rw [sum_range_succ, if_pos h]
  have : 0 ≤ ∑ j ∈ range n, if s j + j • σ = τ then a j * m ^ j else 0 :=
    sum_nonneg fun j _ => by split_ifs; exacts [mul_nonneg (ha j) (pow_nonneg hm j), le_rfl]
  linarith

/-- Far out, the leading term beats all the others together by any margin. -/
theorem leading_wins (hn : 0 < n) (ha : ∀ j, 0 ≤ a j) (han : 0 < a n) (r : ℝ) (hr : 0 ≤ r) :
    ∃ m, 1 ≤ m ∧ (∑ j ∈ range n, a j * m ^ j) + r ≤ a n * m ^ n := by
  set B := ∑ j ∈ range n, a j with hB
  have hB0 : 0 ≤ B := sum_nonneg fun j _ => ha j
  refine ⟨max 1 ((B + r) / a n), le_max_left _ _, ?_⟩
  set m := max 1 ((B + r) / a n) with hm
  have m1 : 1 ≤ m := le_max_left _ _
  have h1 : ∑ j ∈ range n, a j * m ^ j ≤ B * m ^ (n - 1) := by
    rw [hB, sum_mul]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (ha j)
    exact pow_le_pow_right₀ m1 (by have := mem_range.mp hj; omega)
  have h2 : B + r ≤ a n * m := by
    have := le_max_right 1 ((B + r) / a n)
    rw [← hm, div_le_iff₀ han] at this; linarith
  have h3 : (1 : ℝ) ≤ m ^ (n - 1) := one_le_pow₀ m1
  have h4 : m ^ n = m ^ (n - 1) * m := by rw [← pow_succ]; congr 1; omega
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ m ^ (n - 1)), mul_nonneg hr (sub_nonneg.mpr h3)]

/-- **The fundamental theorem of flat algebra**, one direction: divisible signs suffice. -/
theorem flatClosed_of_divisible [Nontrivial A] (hdiv : ∀ n : ℕ, 0 < n → ∀ c : A, ∃ b : A, n • b = c) :
    FlatClosed A := by
  intro n s a hn ha han c r hr
  obtain ⟨τ₀, hτ₀⟩ := exists_ne c
  -- the rays other than `c` that can carry a term, and one more
  let T : A → Finset A := fun σ => (insert τ₀ ((range (n + 1)).image fun j => s j + j • σ)).erase c
  have hT : ∀ σ, (T σ).Nonempty := fun σ => ⟨τ₀, mem_erase.mpr ⟨hτ₀, mem_insert_self _ _⟩⟩
  let g : A → ℝ → ℝ := fun σ m => total n s a σ m c - (T σ).sup' (hT σ) fun τ => total n s a σ m τ
  have hg : ∀ σ, Continuous (g σ) := fun σ =>
    (continuous_total σ c).sub (Continuous.finset_sup'_apply (hT σ) fun τ _ => continuous_total σ τ)
  have out : ∀ σ m τ, τ ≠ c → τ ∉ T σ → total n s a σ m τ = 0 := by
    intro σ m τ hτ h
    refine sum_eq_zero fun j hj => if_neg fun e => h ?_
    exact mem_erase.mpr ⟨hτ, mem_insert_of_mem (mem_image.mpr ⟨j, hj, e⟩)⟩
  have good : ∀ σ m, 0 ≤ m → g σ m = r → FlatIs (total n s a σ m) c r := by
    intro σ m hm h
    have h' : total n s a σ m c = (T σ).sup' (hT σ) (fun τ => total n s a σ m τ) + r := by
      have : total n s a σ m c - (T σ).sup' (hT σ) (fun τ => total n s a σ m τ) = r := h
      linarith
    constructor
    · intro τ hτ
      rw [h']
      by_cases hm' : τ ∈ T σ
      · linarith [le_sup' (fun τ => total n s a σ m τ) hm']
      · rw [out σ m τ hτ hm']
        have h1 := le_sup' (fun τ => total n s a σ m τ) (mem_erase.mpr ⟨hτ₀, mem_insert_self τ₀ _⟩ : τ₀ ∈ T σ)
        have h2 := total_nonneg (n := n) (s := s) ha σ hm τ₀
        linarith
    · obtain ⟨τ, hτ, e⟩ := exists_mem_eq_sup' (hT σ) fun τ => total n s a σ m τ
      exact ⟨τ, (mem_erase.mp hτ).1, by rw [h', e]⟩
  have at0 : ∀ σ τ, total n s a σ 0 τ = if s 0 = τ then a 0 else 0 := by
    intro σ τ
    unfold total
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj; simp [zero_pow hj]
    · intro h; exact absurd (mem_range.mpr (Nat.succ_pos n)) h
  obtain ⟨M, hM1, hM⟩ := leading_wins hn ha han r hr
  have hM0 : 0 ≤ M := by linarith
  by_cases hcase : s 0 = c ∧ r < a 0
  · -- start above `r`; send the leading term to another ray
    obtain ⟨σ, hσ⟩ := hdiv n hn (τ₀ - s n)
    have hlead : s n + n • σ = τ₀ := by rw [hσ]; abel
    have hstart : r ≤ g σ 0 := by
      have : (T σ).sup' (hT σ) (fun τ => total n s a σ 0 τ) ≤ 0 := by
        refine sup'_le _ _ fun τ hτ => ?_
        rw [at0, if_neg]
        rw [hcase.1]; exact (mem_erase.mp hτ).1.symm
      show r ≤ total n s a σ 0 c - _
      rw [at0, if_pos hcase.1]; linarith [hcase.2]
    have hend : g σ M ≤ r := by
      have h1 := total_le (s := s) ha (σ := σ) (τ := c) (by rw [hlead]; exact hτ₀) hM0
      have h2 := le_total (s := s) ha hlead hM0
      have h3 := le_sup' (fun τ => total n s a σ M τ) (mem_erase.mpr ⟨hτ₀, mem_insert_self τ₀ _⟩ : τ₀ ∈ T σ)
      show total n s a σ M c - _ ≤ r
      linarith
    obtain ⟨m, ⟨hm, _⟩, e⟩ := intermediate_value_Icc' hM0 (hg σ).continuousOn ⟨hend, hstart⟩
    exact ⟨σ, m, hm, good σ m hm e⟩
  · -- start at or below `r`; send the leading term to the ray of `c`
    obtain ⟨σ, hσ⟩ := hdiv n hn (c - s n)
    have hlead : s n + n • σ = c := by rw [hσ]; abel
    have hstart : g σ 0 ≤ r := by
      have h1 := le_sup' (fun τ => total n s a σ 0 τ) (mem_erase.mpr ⟨hτ₀, mem_insert_self τ₀ _⟩ : τ₀ ∈ T σ)
      have h2 := total_nonneg (n := n) (s := s) ha σ le_rfl τ₀
      show total n s a σ 0 c - _ ≤ r
      have h3 : total n s a σ 0 c ≤ r := by
        rw [at0]; split_ifs with h
        · exact not_lt.mp fun h' => hcase ⟨h, h'⟩
        · exact hr
      linarith
    have hend : r ≤ g σ M := by
      have h2 := le_total (s := s) ha hlead hM0
      have : (T σ).sup' (hT σ) (fun τ => total n s a σ M τ) ≤ ∑ j ∈ range n, a j * M ^ j :=
        sup'_le _ _ fun τ hτ => total_le ha (by rw [hlead]; exact (mem_erase.mp hτ).1.symm) hM0
      show r ≤ total n s a σ M c - _
      linarith
    obtain ⟨m, ⟨hm, _⟩, e⟩ := intermediate_value_Icc hM0 (hg σ).continuousOn ⟨hstart, hend⟩
    exact ⟨σ, m, hm, good σ m hm e⟩

/-- The other direction: already the equations `xⁿ = (c, 1)` force divisibility. -/
theorem divisible_of_flatClosed (h : FlatClosed A) (n : ℕ) (hn : 0 < n) (c : A) : ∃ b : A, n • b = c := by
  obtain ⟨σ, m, hm, ⟨_, τ, _, h2⟩⟩ := h n (fun _ => 0) (fun j => if j = n then 1 else 0) hn
    (fun j => by split_ifs <;> norm_num) (by simp) c 1 zero_le_one
  refine ⟨σ, ?_⟩
  by_contra hne
  have h0 : total n (fun _ => (0 : A)) (fun j => if j = n then 1 else 0) σ m c = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = n
    · subst hj; rw [if_neg]; rw [zero_add]; exact hne
    · simp [hj]
  have h3 : 0 ≤ total n (fun _ => (0 : A)) (fun j => if j = n then 1 else 0) σ m τ :=
    total_nonneg (fun j => by split_ifs <;> norm_num) σ hm τ
  linarith

/-- **The fundamental theorem of flat algebra.** For a nontrivial group of signs, every flat polynomial equation
of positive degree is solvable if and only if the group is divisible. -/
theorem flatClosed_iff [Nontrivial A] :
    FlatClosed A ↔ ∀ n : ℕ, 0 < n → ∀ c : A, ∃ b : A, n • b = c :=
  ⟨divisible_of_flatClosed, flatClosed_of_divisible⟩

end flat

/-- No finite cyclic group of signs is enough: not the real line, not the tripod, not any level of the tower. -/
theorem not_flatClosed_zmod (N : ℕ) (hN : 2 ≤ N) : ¬ FlatClosed (ZMod N) := by
  intro h
  obtain ⟨b, hb⟩ := divisible_of_flatClosed h N (by omega) 1
  have : Fact (1 < N) := ⟨hN⟩
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hb
  exact zero_ne_one hb

/-- The Prüfer 3-group: the fractions of a turn whose denominator is a power of 3. -/
def Prufer3 : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ k : ℕ, 3 ^ k • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hl, smul_zero, smul_comm, hk, smul_zero, add_zero]
  neg_mem' := by rintro x ⟨k, hk⟩; exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

theorem prufer3_divisible (n : ℕ) (hn : 0 < n) (c : Prufer3) : ∃ b : Prufer3, n • b = c := by
  obtain ⟨x, k, hk⟩ := c
  obtain ⟨v, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by norm_num)
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : AddCircle (1 : ℚ) := ((q / 3 ^ v : ℚ) : AddCircle (1 : ℚ))
  have hy : 3 ^ v • y = ((q : ℚ) : AddCircle (1 : ℚ)) := by
    show (3 ^ v) • ((q / 3 ^ v : ℚ) : AddCircle (1 : ℚ)) = _
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1; push_cast; field_simp
  have hy0 : 3 ^ (k + v) • y = 0 := by rw [pow_add, mul_smul, hy]; exact hk
  have cop : Nat.Coprime w (3 ^ (k + v)) :=
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hw).symm)
  obtain ⟨u, hu⟩ : ∃ u : ℤ, ∃ z : ℤ, (w : ℤ) * u = 1 + z * 3 ^ (k + v) := by
    have := Nat.gcd_eq_gcd_ab w (3 ^ (k + v))
    rw [cop.gcd_eq_one] at this
    refine ⟨Nat.gcdA w (3 ^ (k + v)), -Nat.gcdB w (3 ^ (k + v)), ?_⟩
    push_cast at this; linarith
  obtain ⟨z, hz⟩ := hu
  have hy0' : ((3 : ℤ) ^ (k + v)) • y = 0 := by
    have : ((3 : ℤ) ^ (k + v)) • y = (3 ^ (k + v) : ℕ) • y := by rw [← natCast_zsmul]; push_cast; rfl
    rw [this, hy0]
  refine ⟨⟨u • y, k + v, by rw [smul_comm, hy0, smul_zero]⟩, Subtype.ext ?_⟩
  show (3 ^ v * w) • (u • y) = ((q : ℚ) : AddCircle (1 : ℚ))
  rw [← hy, mul_smul]
  congr 1
  rw [← natCast_zsmul, smul_smul, hz, add_smul, one_smul, mul_smul, hy0', smul_zero, add_zero]

instance : Nontrivial Prufer3 := by
  refine ⟨⟨⟨((1 / 3 : ℚ) : AddCircle (1 : ℚ)), 1, ?_⟩, 0, ?_⟩⟩
  · rw [pow_one, ← AddCircle.coe_nsmul]
    have : (3 • (1 / 3 : ℚ)) = 1 := by norm_num
    rw [this]; exact AddCircle.coe_period 1
  · intro h
    have h1 : ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) = 0 := congrArg Subtype.val h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp h1
    have h2 : (k : ℚ) * 3 = 1 := by rw [zsmul_eq_mul, mul_one] at hk; rw [hk]; norm_num
    have h3 : k * 3 = 1 := by exact_mod_cast h2
    omega

/-- **With the whole tower of signs, every flat polynomial equation is solvable.** -/
theorem prufer_flatClosed [DecidableEq Prufer3] : FlatClosed Prufer3 :=
  flatClosed_of_divisible prufer3_divisible

/-! ## §8  A flat cubic with eight zeros -/

/-- The magnitudes `10, 19, 19, 10`. -/
def co : ℕ → ℝ := fun j => if j = 0 then 10 else if j = 1 then 19 else if j = 2 then 19 else 10

theorem tot1 (m : ℝ) : (total 3 (fun _ => (0 : ZMod 3)) co 1 m 0 = 10 + 10 * m ^ 3) ∧
    (total 3 (fun _ => (0 : ZMod 3)) co 1 m 1 = 19 * m) ∧ (total 3 (fun _ => (0 : ZMod 3)) co 1 m 2 = 19 * m ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [total, sum_range_succ, sum_range_zero]
  · rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; norm_num [co]
  · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)]; norm_num [co]
  · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]; norm_num [co]

theorem tot2 (m : ℝ) : (total 3 (fun _ => (0 : ZMod 3)) co 2 m 0 = 10 + 10 * m ^ 3) ∧
    (total 3 (fun _ => (0 : ZMod 3)) co 2 m 2 = 19 * m) ∧ (total 3 (fun _ => (0 : ZMod 3)) co 2 m 1 = 19 * m ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [total, sum_range_succ, sum_range_zero]
  · rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; norm_num [co]
  · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)]; norm_num [co]
  · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]; norm_num [co]

/-- `x = (σ, m)` is a nonzero flat zero of `10 + 19x + 19x² + 10x³` on the tripod. -/
def IsZero (z : ZMod 3 × ℝ) : Prop := 0 < z.2 ∧ ∃ c, FlatIs (total 3 (fun _ => (0 : ZMod 3)) co z.1 z.2) c 0

theorem isZero_of (σ : ZMod 3) (hσ : σ = 1 ∨ σ = 2) (m : ℝ) (hm : 0 < m)
    (h : (10 + 10 * m ^ 3 = 19 * m ∧ m ≤ 1) ∨ (10 + 10 * m ^ 3 = 19 * m ^ 2 ∧ 1 ≤ m)) : IsZero (σ, m) := by
  refine ⟨hm, 0, ?_⟩
  have all : ∀ τ : ZMod 3, τ ≠ 0 → τ = 1 ∨ τ = 2 := by decide
  have ne1 : (1 : ZMod 3) ≠ 0 := by decide
  have ne2 : (2 : ZMod 3) ≠ 0 := by decide
  rcases hσ with rfl | rfl
  · obtain ⟨t0, t1, t2⟩ := tot1 m
    constructor
    · intro τ hτ
      rcases all τ hτ with rfl | rfl <;> simp only [t0, t1, t2] <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> nlinarith
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨1, ne1, by simp only [t0, t1]; linarith⟩
      · exact ⟨2, ne2, by simp only [t0, t2]; linarith⟩
  · obtain ⟨t0, t2, t1⟩ := tot2 m
    constructor
    · intro τ hτ
      rcases all τ hτ with rfl | rfl <;> simp only [t0, t1, t2] <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> nlinarith
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨2, ne2, by simp only [t0, t2]; linarith⟩
      · exact ⟨1, ne1, by simp only [t0, t1]; linarith⟩

theorem isZero_only {σ : ZMod 3} {m : ℝ} (h : IsZero (σ, m)) :
    (σ = 1 ∨ σ = 2) ∧ (10 * m ^ 3 - 19 * m + 10 = 0 ∨ 10 * m ^ 3 - 19 * m ^ 2 + 10 = 0) := by
  obtain ⟨hm, c, hc, τ, hτ, e⟩ := h
  simp only at hm hc e
  have all : ∀ τ : ZMod 3, τ = 0 ∨ τ = 1 ∨ τ = 2 := by decide
  have m3 : 0 < m ^ 3 := by positivity
  have m2 : 0 < m ^ 2 := by positivity
  -- the totals `p = 10 + 10m³`, `q = 19m`, `r = 19m²`: the last two never tie at the top
  have tie : 19 * m = 19 * m ^ 2 → 10 + 10 * m ^ 3 ≤ 19 * m → False := by
    intro h1 h2
    have h3 : m * (m - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hm.ne' h4
    · have : m = 1 := by linarith
      subst this; norm_num at h2
  have fin : ∀ t : ZMod 3 → ℝ, ∀ u v : ZMod 3, (∀ w, w = 0 ∨ w = u ∨ w = v) → u ≠ 0 → v ≠ 0 →
      t 0 = 10 + 10 * m ^ 3 → t u = 19 * m → t v = 19 * m ^ 2 → (∀ τ, τ ≠ c → t τ + 0 ≤ t c) → t τ + 0 = t c →
      10 * m ^ 3 - 19 * m + 10 = 0 ∨ 10 * m ^ 3 - 19 * m ^ 2 + 10 = 0 := by
    intro t u v hw hu hv t0 t1 t2 hmax he
    rcases hw c with h | h | h <;> rcases hw τ with k | k | k
    · exact absurd (k.trans h.symm) hτ
    · left; rw [h, k, t0, t1] at he; linarith
    · right; rw [h, k, t0, t2] at he; linarith
    · left; rw [h, k, t0, t1] at he; linarith
    · exact absurd (k.trans h.symm) hτ
    · have h0 := hmax 0 (by rw [h]; exact hu.symm)
      rw [h, k, t1, t2] at he; rw [h, t0, t1] at h0
      exact (tie (by linarith) (by linarith)).elim
    · right; rw [h, k, t0, t2] at he; linarith
    · have h0 := hmax 0 (by rw [h]; exact hv.symm)
      rw [h, k, t1, t2] at he; rw [h, t0, t2] at h0
      exact (tie (by linarith) (by linarith)).elim
    · exact absurd (k.trans h.symm) hτ
  rcases all σ with rfl | rfl | rfl
  · exfalso
    have t0 : total 3 (fun _ => (0 : ZMod 3)) co 0 m 0 = 10 + 19 * m + 19 * m ^ 2 + 10 * m ^ 3 := by
      simp only [total, sum_range_succ, sum_range_zero]
      rw [if_pos (by decide), if_pos (by decide), if_pos (by decide), if_pos (by decide)]; norm_num [co]
    have tn : ∀ τ : ZMod 3, τ ≠ 0 → total 3 (fun _ => (0 : ZMod 3)) co 0 m τ = 0 := by
      intro τ hτ
      refine sum_eq_zero fun j _ => if_neg fun e => hτ ?_
      rw [← e]; simp
    by_cases h0 : c = 0
    · subst h0; rw [t0, tn τ hτ] at e; linarith
    · have := hc 0 (Ne.symm h0); rw [t0, tn c h0] at this; linarith
  · obtain ⟨t0, t1, t2⟩ := tot1 m
    exact ⟨Or.inl rfl, fin _ 1 2 all (by decide) (by decide) t0 t1 t2 hc e⟩
  · obtain ⟨t0, t2, t1⟩ := tot2 m
    exact ⟨Or.inr rfl, fin _ 2 1 (by decide) (by decide) (by decide) t0 t2 t1 hc e⟩

/-- **A flat cubic with exactly eight zeros.** The conjectured maximum on the tripod was `(3 − 1) · 3 = 6`. -/
theorem eight_zeros : {z : ZMod 3 × ℝ | IsZero z}.ncard = 8 := by
  have c1 : Continuous fun m : ℝ => 10 * m ^ 3 - 19 * m + 10 := by fun_prop
  have c2 : Continuous fun m : ℝ => 10 * m ^ 3 - 19 * m ^ 2 + 10 := by fun_prop
  obtain ⟨a, ⟨a0, a1⟩, ha⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 4 / 5) c1.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  obtain ⟨b, ⟨b0, b1⟩, hb⟩ := intermediate_value_Ioo (by norm_num : (4 / 5 : ℝ) ≤ 1) c1.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  obtain ⟨c, ⟨c0, c1'⟩, hc⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 5 / 4) c2.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  obtain ⟨d, ⟨d0, d1⟩, hd⟩ := intermediate_value_Ioo (by norm_num : (5 / 4 : ℝ) ≤ 2) c2.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  simp only at ha hb hc hd
  have key : {z : ZMod 3 × ℝ | IsZero z} =
      (({1, 2} : Finset (ZMod 3)) ×ˢ ({a, b, c, d} : Finset ℝ) : Finset (ZMod 3 × ℝ)) := by
    ext ⟨σ, m⟩
    simp only [Set.mem_ofPred_eq, coe_product, Set.mem_prod, mem_coe, mem_insert, mem_singleton]
    constructor
    · intro hz
      obtain ⟨hσ, hr⟩ := isZero_only hz
      have hm : 0 < m := hz.1
      refine ⟨hσ, ?_⟩
      rcases hr with hr | hr
      · by_contra hne
        simp only [not_or] at hne
        have q1 : 10 * (m ^ 2 + m * a + a ^ 2) - 19 = 0 :=
          (mul_eq_zero.mp (show (m - a) * (10 * (m ^ 2 + m * a + a ^ 2) - 19) = 0 by linarith)).resolve_left
            (sub_ne_zero.mpr hne.1)
        have q2 : 10 * (m ^ 2 + m * b + b ^ 2) - 19 = 0 :=
          (mul_eq_zero.mp (show (m - b) * (10 * (m ^ 2 + m * b + b ^ 2) - 19) = 0 by linarith)).resolve_left
            (sub_ne_zero.mpr hne.2.1)
        have q3 : m + a + b = 0 :=
          (mul_eq_zero.mp (show (a - b) * (m + a + b) = 0 by linarith)).resolve_left (by linarith)
        linarith
      · by_contra hne
        simp only [not_or] at hne
        have q1 : 10 * (m ^ 2 + m * c + c ^ 2) - 19 * (m + c) = 0 :=
          (mul_eq_zero.mp (show (m - c) * (10 * (m ^ 2 + m * c + c ^ 2) - 19 * (m + c)) = 0 by
            linarith)).resolve_left (sub_ne_zero.mpr hne.2.2.1)
        have q2 : 10 * (m ^ 2 + m * d + d ^ 2) - 19 * (m + d) = 0 :=
          (mul_eq_zero.mp (show (m - d) * (10 * (m ^ 2 + m * d + d ^ 2) - 19 * (m + d)) = 0 by
            linarith)).resolve_left (sub_ne_zero.mpr hne.2.2.2)
        have q3 : 10 * (m + c + d) - 19 = 0 :=
          (mul_eq_zero.mp (show (c - d) * (10 * (m + c + d) - 19) = 0 by linarith)).resolve_left (by linarith)
        have q5 : 10 * (c ^ 2 + c * d + d ^ 2) - 19 * (c + d) = 0 :=
          (mul_eq_zero.mp (show (c - d) * (10 * (c ^ 2 + c * d + d ^ 2) - 19 * (c + d)) = 0 by
            linarith)).resolve_left (by linarith)
        -- the three roots would have product `-1`
        have q4 : m * c * d = -1 := by
          linear_combination (c * d / 10) * q3 + (1 / 10) * hc - (c / 10) * q5
        have c0' : 0 < c := by linarith
        have d0' : 0 < d := by linarith
        have : 0 < m * c * d := by positivity
        linarith
    · rintro ⟨hσ, rfl | rfl | rfl | rfl⟩
      · exact isZero_of σ hσ _ a0 (Or.inl ⟨by linarith, by linarith⟩)
      · exact isZero_of σ hσ _ (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
      · exact isZero_of σ hσ _ (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
      · exact isZero_of σ hσ _ (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
  have e2 : ({a, b, c, d} : Finset ℝ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; intro h; linarith
    · simp only [mem_insert, mem_singleton]; rintro (h | h) <;> linarith
    · simp only [mem_insert, mem_singleton]; rintro (h | h | h) <;> linarith
  rw [key, Set.ncard_coe_finset, card_product, e2]
  rfl

/-- The conjecture on the tripod: a flat polynomial of degree `n` with finitely many nonzero zeros has at most
`(3 − 1) n` of them. -/
def ZeroConjecture : Prop :=
  ∀ (n : ℕ) (s : ℕ → ZMod 3) (a : ℕ → ℝ), 0 < n → (∀ j, 0 ≤ a j) → 0 < a n →
    {z : ZMod 3 × ℝ | 0 < z.2 ∧ ∃ c, FlatIs (total n s a z.1 z.2) c 0}.Finite →
      {z : ZMod 3 × ℝ | 0 < z.2 ∧ ∃ c, FlatIs (total n s a z.1 z.2) c 0}.ncard ≤ 2 * n

/-- **The zero conjecture is false.** -/
theorem not_zeroConjecture : ¬ ZeroConjecture := by
  intro h
  have h8 := eight_zeros
  have := h 3 (fun _ => 0) co (by norm_num) (fun j => by unfold co; split_ifs <;> norm_num) (by norm_num [co])
    (Set.finite_of_ncard_ne_zero (by change {z : ZMod 3 × ℝ | IsZero z}.ncard ≠ 0; omega))
  change {z : ZMod 3 × ℝ | IsZero z}.ncard ≤ 2 * 3 at this
  omega

end Beyond

#print axioms Beyond.cls_cm
#print axioms Beyond.semigroup_hom_factors
#print axioms Beyond.real_semigroup_hom_const
#print axioms Beyond.parity_nontrivial
#print axioms Beyond.hom_classify
#print axioms Beyond.relabel_hom
#print axioms Beyond.mul_classify
#print axioms Beyond.ring_hom_classify
#print axioms Beyond.hom_prod
#print axioms Beyond.no_continuous_monoid
#print axioms Beyond.flatClosed_iff
#print axioms Beyond.not_flatClosed_zmod
#print axioms Beyond.prufer_flatClosed
#print axioms Beyond.eight_zeros
#print axioms Beyond.not_zeroConjecture
