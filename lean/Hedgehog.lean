/-
# The symmetries of the hedgehog are a Galois group

A hedgehog with `N` rays: a number is `0`, or a sign in `ZMod N` with a magnitude `m > 0`.
Combination `cm` is the tug of war (twice the midpoint); fusion `fu` adds signs and multiplies magnitudes.
For `N = 3` this is the triaxial system of `Triaxial.lean`; for `N = 3ⁿ` it is level `n` of the tower of signs.

Main results:
* `act_isAut`: multiplying every sign by a unit `u` of `ZMod N` is a symmetry (combination only asks whether
  two signs are equal, so it cannot see angles).
* `isAut_iff`: these are the only symmetries.
* `autEquivUnits`: the symmetry group is `(ZMod N)ˣ`.
* `autEquivGal`: hence it is isomorphic to the Galois group of the `N`-th cyclotomic field over `ℚ`.
* `epow_cm_iff`: the power maps (exponent pairs `(k, x)`) that respect combination are exactly the symmetries.
* `eta_conjugate`, `orbits_nine`: on nine rays a symmetry fixes `+`, `−`, `|` and moves `η` to `−η`; the nine
  signs fall into three classes, by the level at which they first appear.
For `N = 3` the group has two elements: the identity and the mirror (complex conjugation).
-/
import Mathlib

namespace Hedgehog

variable (N : ℕ)

/-- A hedgehog number: `0`, or a sign in `ZMod N` and a magnitude `m > 0`. -/
inductive HNum
  | zero : HNum
  | mk (s : ZMod N) (m : ℝ) (hm : 0 < m) : HNum

variable {N}
open HNum

theorem mk_eq {s t : ZMod N} {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hs : s = t) (h : m = n) :
    mk s m hm = mk t n hn := by subst hs; subst h; rfl

/-- Combination: same sign, magnitudes add; different signs, the bigger wins by the difference. -/
noncomputable def cm : HNum N → HNum N → HNum N
  | zero, b => b
  | mk s m hm, zero => mk s m hm
  | mk s m hm, mk t n hn =>
    if s = t then mk s (m + n) (add_pos hm hn)
    else if h : n < m then mk s (m - n) (sub_pos.mpr h)
    else if h' : m < n then mk t (n - m) (sub_pos.mpr h')
    else zero

/-- Fusion: add signs, multiply magnitudes. -/
def fu : HNum N → HNum N → HNum N
  | zero, _ => zero
  | mk _ _ _, zero => zero
  | mk s m hm, mk t n hn => mk (s + t) (m * n) (mul_pos hm hn)

/-- `+1`, the identity of fusion. -/
def pOne : HNum N := mk 0 1 one_pos

/-- Multiply every sign by `u`. -/
def act (u : ZMod N) : HNum N → HNum N
  | zero => zero
  | mk s m hm => mk (u * s) m hm

/-- A symmetry: a bijection preserving combination and fusion. -/
def IsAut (f : HNum N → HNum N) : Prop :=
  Function.Bijective f ∧ (∀ x y, f (cm x y) = cm (f x) (f y)) ∧ ∀ x y, f (fu x y) = fu (f x) (f y)

/-! ## Units give symmetries -/

theorem act_cm (u : (ZMod N)ˣ) (x y : HNum N) :
    act (u : ZMod N) (cm x y) = cm (act u x) (act u y) := by
  cases x with
  | zero => cases y <;> rfl
  | mk s m hm =>
    cases y with
    | zero => rfl
    | mk t n hn =>
      show act (u : ZMod N) (cm (mk s m hm) (mk t n hn)) = cm (mk ((u : ZMod N) * s) m hm) (mk ((u : ZMod N) * t) n hn)
      simp only [cm]
      by_cases hst : s = t
      · subst hst; simp [act]
      · have h2 : ¬ ((u : ZMod N) * s = u * t) := fun h => hst ((Units.mul_right_inj u).mp h)
        rw [if_neg hst, if_neg h2]
        split_ifs <;> rfl

theorem act_fu (u : ZMod N) (x y : HNum N) : act u (fu x y) = fu (act u x) (act u y) := by
  cases x with
  | zero => rfl
  | mk s m hm =>
    cases y with
    | zero => rfl
    | mk t n hn => exact mk_eq _ _ (mul_add u s t) rfl

theorem act_mul (u v : ZMod N) (x : HNum N) : act (u * v) x = act u (act v x) := by
  cases x with
  | zero => rfl
  | mk s m hm => exact mk_eq _ _ (mul_assoc u v s) rfl

theorem act_one (x : HNum N) : act 1 x = x := by
  cases x with
  | zero => rfl
  | mk s m hm => exact mk_eq _ _ (one_mul s) rfl

theorem act_bijective (u : (ZMod N)ˣ) : Function.Bijective (act (u : ZMod N) : HNum N → HNum N) := by
  have l : ∀ x : HNum N, act (↑u⁻¹ : ZMod N) (act (u : ZMod N) x) = x := fun x => by
    rw [← act_mul, Units.inv_mul, act_one]
  have r : ∀ x : HNum N, act (u : ZMod N) (act (↑u⁻¹ : ZMod N) x) = x := fun x => by
    rw [← act_mul, Units.mul_inv, act_one]
  exact ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩

/-- **Every unit of `ZMod N` is a symmetry.** -/
theorem act_isAut (u : (ZMod N)ˣ) : IsAut (act (u : ZMod N) : HNum N → HNum N) :=
  ⟨act_bijective u, act_cm u, act_fu (u : ZMod N)⟩

/-! ## There are no other symmetries -/

/-- Fusion powers. -/
def pw (x : HNum N) : ℕ → HNum N
  | 0 => pOne
  | k + 1 => fu (pw x k) x

theorem pw_mk (s : ZMod N) (m : ℝ) (hm : 0 < m) (k : ℕ) :
    pw (mk s m hm) k = mk ((k : ZMod N) * s) (m ^ k) (pow_pos hm k) := by
  induction k with
  | zero => exact mk_eq _ _ (by simp) (by simp)
  | succ k ih => rw [pw, ih]; exact mk_eq _ _ (by push_cast; ring) (by ring)

theorem pw_N (s : ZMod N) (m : ℝ) (hm : 0 < m) :
    pw (mk s m hm) N = mk 0 (m ^ N) (pow_pos hm N) := by
  rw [pw_mk]; exact mk_eq _ _ (by simp) rfl

theorem fu_pOne (x : HNum N) : fu x pOne = x := by
  cases x with
  | zero => rfl
  | mk s m hm => exact mk_eq _ _ (add_zero s) (mul_one m)

/-- A nonzero number written as a sign and a magnitude. -/
theorem exists_mk {x : HNum N} (hx : x ≠ zero) : ∃ s m hm, x = mk s m hm := by
  cases x with
  | zero => exact absurd rfl hx
  | mk s m hm => exact ⟨s, m, hm, rfl⟩

section converse

variable {f : HNum N → HNum N} (hf : IsAut f)
include hf

theorem aut_zero : f zero = zero := by
  have h := hf.2.1 zero zero
  change f zero = cm (f zero) (f zero) at h
  cases hz : f zero with
  | zero => rfl
  | mk s m hm =>
    rw [hz] at h
    simp only [cm, if_true, mk.injEq] at h
    linarith [h.2]

theorem aut_ne_zero {x : HNum N} (hx : x ≠ zero) : f x ≠ zero := fun h =>
  hx (hf.1.1 (h.trans (aut_zero hf).symm))

theorem aut_pOne : f pOne = pOne := by
  obtain ⟨x, hx⟩ := hf.1.2 pOne
  have h : fu (f x) (f pOne) = f x := by rw [← hf.2.2, fu_pOne]
  rw [hx] at h
  cases he : f pOne with
  | zero => rw [he] at h; exact absurd h (by simp [fu, pOne])
  | mk t n hn =>
    rw [he] at h
    simp only [fu, pOne, mk.injEq] at h
    exact mk_eq _ _ (by simpa using h.1) (by simpa using h.2)

theorem aut_pw (x : HNum N) (k : ℕ) : f (pw x k) = pw (f x) k := by
  induction k with
  | zero => exact aut_pOne hf
  | succ k ih => rw [pw, hf.2.2, ih, pw]

variable [NeZero N]

/-- **The ray of `+` is preserved**: `+m` goes to some `+m'`. (Every `+m` is an `N`-th power, and every
`N`-th power is on the ray of `+`.) -/
theorem aut_plus (m : ℝ) (hm : 0 < m) : ∃ n hn, f (mk 0 m hm) = mk 0 n hn := by
  have hN : N ≠ 0 := NeZero.ne N
  set r := m ^ ((N : ℝ)⁻¹) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hm _
  have hrm : mk (0 : ZMod N) m hm = pw (mk 0 r hr0) N := by
    rw [pw_N]; exact mk_eq _ _ rfl (Real.rpow_inv_natCast_pow hm.le hN).symm
  obtain ⟨s', r', hr', he⟩ := exists_mk (aut_ne_zero hf (x := mk 0 r hr0) (by simp))
  rw [hrm, aut_pw hf, he, pw_N]
  exact ⟨_, _, rfl⟩

/-- The magnitude map on the ray of `+`. -/
noncomputable def G (f : HNum N → HNum N) (m : ℝ) : ℝ :=
  match f (if hm : 0 < m then mk 0 m hm else zero) with
  | zero => 0
  | mk _ n _ => n

omit hf [NeZero N] in
theorem G_of {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : f (mk 0 m hm) = mk 0 n hn) : G f m = n := by
  simp only [G, dif_pos hm, h]

theorem G_spec (m : ℝ) (hm : 0 < m) : ∃ hn : 0 < G f m, f (mk 0 m hm) = mk 0 (G f m) hn := by
  obtain ⟨n, hn, h⟩ := aut_plus hf m hm
  rw [G_of hm hn h]; exact ⟨hn, h⟩

theorem G_add (m n : ℝ) (hm : 0 < m) (hn : 0 < n) : G f (m + n) = G f m + G f n := by
  obtain ⟨hm', em⟩ := G_spec hf m hm
  obtain ⟨hn', en⟩ := G_spec hf n hn
  have : f (mk 0 (m + n) (add_pos hm hn)) = mk 0 (G f m + G f n) (add_pos hm' hn') := by
    have hc : cm (mk (0 : ZMod N) m hm) (mk 0 n hn) = mk 0 (m + n) (add_pos hm hn) := by simp [cm]
    rw [← hc, hf.2.1, em, en]; simp [cm]
  exact G_of _ _ this

omit [NeZero N] in
theorem G_one : G f 1 = 1 := G_of one_pos one_pos (aut_pOne hf)

omit hf [NeZero N] in
/-- **A positive additive map of the positive reals with `G 1 = 1` is the identity.** -/
theorem additive_eq_id (G : ℝ → ℝ) (hpos : ∀ x, 0 < x → 0 < G x)
    (hadd : ∀ x y, 0 < x → 0 < y → G (x + y) = G x + G y) (h1 : G 1 = 1) :
    ∀ x, 0 < x → G x = x := by
  -- multiples
  have hmul : ∀ (k : ℕ) (y : ℝ), 0 < y → G ((k + 1 : ℕ) * y) = (k + 1 : ℕ) * G y := by
    intro k y hy
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * y := mul_pos (by positivity) hy
      rw [show (((k + 1 + 1 : ℕ)) : ℝ) * y = ((k + 1 : ℕ) : ℝ) * y + y by push_cast; ring,
        hadd _ _ hk hy, ih]
      push_cast; ring
  -- positive rationals are fixed
  have hrat : ∀ q : ℚ, 0 < q → G q = q := by
    intro q hq
    obtain ⟨a, ha⟩ : ∃ a : ℕ, q.num = (a + 1 : ℕ) := by
      have := Rat.num_pos.mpr hq
      exact ⟨q.num.toNat - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, q.den = b + 1 := ⟨q.den - 1, by have := q.den_pos; omega⟩
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have key : ((b + 1 : ℕ) : ℝ) * (q : ℝ) = ((a + 1 : ℕ) : ℝ) * 1 := by
      have h := Rat.mul_den_eq_num q
      rw [ha, hb] at h
      have h' : ((q * ((b + 1 : ℕ) : ℚ) : ℚ) : ℝ) = (((a + 1 : ℕ) : ℤ) : ℚ) := by
        rw [h]
      push_cast at h' ⊢; linarith
    have e1 := hmul b q hqr
    have e2 := hmul a 1 one_pos
    rw [key, e2, h1] at e1
    have hb0 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have h3 : ((b + 1 : ℕ) : ℝ) * G q = ((b + 1 : ℕ) : ℝ) * q := by linarith
    exact mul_left_cancel₀ hb0.ne' h3
  intro x hx
  rcases lt_trichotomy (G x) x with h | h | h
  · exfalso
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq0 : (0 : ℝ) < q := lt_trans (hpos x hx) hq1
    have := hadd q (x - q) hq0 (by linarith)
    rw [add_sub_cancel] at this
    rw [hrat q (by exact_mod_cast hq0)] at this
    linarith [hpos (x - q) (by linarith)]
  · exact h
  · exfalso
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq0 : (0 : ℝ) < q := lt_trans hx hq1
    have := hadd x (q - x) hx (by linarith)
    rw [add_sub_cancel] at this
    rw [hrat q (by exact_mod_cast hq0)] at this
    linarith [hpos (q - x) (by linarith)]

/-- **The ray of `+` is fixed pointwise.** -/
theorem aut_plus_fixed (m : ℝ) (hm : 0 < m) : f (mk 0 m hm) = mk 0 m hm := by
  obtain ⟨hn, e⟩ := G_spec hf m hm
  have hG := additive_eq_id (G f) (fun x hx => (G_spec hf x hx).1) (G_add hf) (G_one hf) m hm
  rw [e]; exact mk_eq _ _ rfl hG

/-- The sign map: where `f` sends the unit number of sign `s`. -/
noncomputable def σ (f : HNum N → HNum N) (s : ZMod N) : ZMod N :=
  match f (mk s 1 one_pos) with
  | zero => 0
  | mk t _ _ => t

/-- **Unit numbers go to unit numbers**: `f (s, 1) = (σ s, 1)`. -/
theorem aut_unit (s : ZMod N) : f (mk s 1 one_pos) = mk (σ f s) 1 one_pos := by
  obtain ⟨t, r, hr, he⟩ := exists_mk (aut_ne_zero hf (x := mk s 1 one_pos) (by simp))
  have hp := aut_pw hf (mk s 1 one_pos) N
  rw [pw_N, he, pw_N] at hp
  have h1 : f (mk 0 (1 ^ N) (pow_pos one_pos N)) = pOne := by
    rw [aut_plus_fixed hf]; exact mk_eq _ _ rfl (one_pow N)
  rw [h1] at hp
  simp only [pOne, mk.injEq] at hp
  have hr1 : r = 1 := (pow_eq_one_iff_of_nonneg hr.le (NeZero.ne N)).mp hp.2.symm
  have hσ : σ f s = t := by simp only [σ, he]
  rw [he, hσ]; exact mk_eq _ _ rfl hr1

theorem σ_add (s t : ZMod N) : σ f (s + t) = σ f s + σ f t := by
  have h : fu (mk s 1 one_pos) (mk t 1 one_pos) = (mk (s + t) 1 one_pos : HNum N) :=
    mk_eq _ _ rfl (one_mul 1)
  have := hf.2.2 (mk s 1 one_pos) (mk t 1 one_pos)
  rw [h, aut_unit hf, aut_unit hf, aut_unit hf] at this
  simp only [fu, mk.injEq] at this
  exact this.1

theorem σ_eq_mul (s : ZMod N) : σ f s = s * σ f 1 := by
  have hk : ∀ k : ℕ, σ f (k : ZMod N) = (k : ZMod N) * σ f 1 := by
    intro k
    induction k with
    | zero =>
      have := σ_add hf 0 0
      simp only [add_zero] at this
      show σ f ((0 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) * σ f 1
      rw [Nat.cast_zero, zero_mul]
      linear_combination -this
    | succ k ih => push_cast; rw [σ_add hf, ih]; ring
  have := hk s.val
  rwa [ZMod.natCast_zmod_val] at this

theorem σ_injective : Function.Injective (σ f) := by
  intro s t h
  have : f (mk s 1 one_pos) = f (mk t 1 one_pos) := by rw [aut_unit hf, aut_unit hf, h]
  have := hf.1.1 this
  simp only [mk.injEq] at this
  exact this.1

theorem σ_one_isUnit : IsUnit (σ f 1) := by
  have hinj : Function.Injective (fun s : ZMod N => s * σ f 1) := by
    intro s t h
    apply σ_injective hf
    simp only at h
    rw [σ_eq_mul hf s, σ_eq_mul hf t, h]
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.mp hinj) 1
  exact IsUnit.of_mul_eq_one v (by rw [mul_comm]; exact hv)

/-- **Every symmetry multiplies the signs by a unit.** -/
theorem aut_eq_act : f = act (σ f 1) := by
  funext x
  cases x with
  | zero => exact aut_zero hf
  | mk s m hm =>
    have h : (mk s m hm : HNum N) = fu (mk s 1 one_pos) (mk 0 m hm) := mk_eq _ _ (by simp) (by simp)
    rw [h, hf.2.2, aut_unit hf, aut_plus_fixed hf]
    exact mk_eq _ _ (by rw [σ_eq_mul hf s]; simp [mul_comm]) (by simp)

end converse

variable [NeZero N]

/-- **The symmetries of the `N`-ray hedgehog are exactly the multiplications by units of `ZMod N`.** -/
theorem isAut_iff (f : HNum N → HNum N) : IsAut f ↔ ∃ u : (ZMod N)ˣ, f = act (u : ZMod N) := by
  constructor
  · intro hf
    exact ⟨(σ_one_isUnit hf).unit, by rw [IsUnit.unit_spec]; exact aut_eq_act hf⟩
  · rintro ⟨u, rfl⟩; exact act_isAut u

omit [NeZero N] in
theorem act_injective : Function.Injective (fun u : (ZMod N)ˣ => (act (u : ZMod N) : HNum N → HNum N)) := by
  intro u v h
  have := congrFun h (mk 1 1 one_pos)
  simp only [act, mul_one, mk.injEq] at this
  exact Units.ext this.1

/-! ## The symmetry group -/

/-- The symmetries, as a group of permutations. -/
def autGroup : Subgroup (Equiv.Perm (HNum N)) where
  carrier := {e | (∀ x y, e (cm x y) = cm (e x) (e y)) ∧ ∀ x y, e (fu x y) = fu (e x) (e y)}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨fun x y => by simp [hb1, ha1], fun x y => by simp [hb2, ha2]⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  inv_mem' := by
    rintro e ⟨h1, h2⟩
    refine ⟨fun x y => e.injective ?_, fun x y => e.injective ?_⟩
    · simp [h1]
    · simp [h2]

/-- A unit as a permutation. -/
noncomputable def actPerm (u : (ZMod N)ˣ) : Equiv.Perm (HNum N) :=
  Equiv.ofBijective _ (act_bijective u)

noncomputable def actHom : (ZMod N)ˣ →* autGroup (N := N) where
  toFun u := ⟨actPerm u, fun x y => act_cm u x y, fun x y => act_fu (u : ZMod N) x y⟩
  map_one' := by ext x; exact act_one x
  map_mul' u v := by ext x; exact act_mul _ _ x

/-- **The symmetry group of the `N`-ray hedgehog is `(ZMod N)ˣ`.** -/
noncomputable def autEquivUnits : (ZMod N)ˣ ≃* autGroup (N := N) :=
  MulEquiv.ofBijective actHom
    ⟨fun u v h => act_injective (funext fun x => by
        have h' := congrArg (fun e : autGroup (N := N) => (e.1 : Equiv.Perm (HNum N)) x) h
        exact h'),
     fun e => by
      obtain ⟨u, hu⟩ := (isAut_iff (e.1 : Equiv.Perm (HNum N))).mp ⟨Equiv.bijective e.1, e.2.1, e.2.2⟩
      exact ⟨u, Subtype.ext (Equiv.ext fun x => (congrFun hu x).symm)⟩⟩

/-- **The symmetry group of the `N`-ray hedgehog is the Galois group of `ℚ(ζ_N)` over `ℚ`.** -/
noncomputable def autEquivGal :
    autGroup (N := N) ≃* Gal(CyclotomicField N ℚ/ℚ) :=
  autEquivUnits.symm.trans
    (@IsCyclotomicExtension.autEquivPow N _ ℚ _ (CyclotomicField N ℚ) _ _ _
      (CyclotomicField.isCyclotomicExtension N ℚ)
      (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne N)))).symm

/-! ## Power maps -/

/-- The power map with exponent pair `(k, x)`: multiply the sign by `k`, raise the magnitude to `x`. -/
noncomputable def epow (k : ZMod N) (x : ℝ) : HNum N → HNum N
  | zero => zero
  | mk s m hm => mk (k * s) (m ^ x) (Real.rpow_pos_of_pos hm x)

omit [NeZero N] in
theorem epow_one (u : ZMod N) : epow u 1 = (act u : HNum N → HNum N) := by
  funext a
  cases a with
  | zero => rfl
  | mk s m hm => exact mk_eq _ _ rfl (Real.rpow_one m)

/-- **The power maps that respect combination are exactly the symmetries**: the exponent pairs `(u, 1)` with
`u` a unit. -/
theorem epow_cm_iff (k : ZMod N) (x : ℝ) :
    (∀ a b, epow k x (cm a b) = cm (epow k x a) (epow k x b)) ↔ IsUnit k ∧ x = 1 := by
  constructor
  · intro h
    have h2 : (2 : ℝ) ^ x = 2 := by
      have := h (mk 0 1 one_pos) (mk 0 1 one_pos)
      simp only [cm, epow, if_true, mk.injEq, Real.one_rpow] at this
      have e := this.2
      norm_num at e
      exact e
    have hx : x = 1 := by
      rcases lt_trichotomy x 1 with hl | he | hg
      · have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hl
        rw [Real.rpow_one] at this; linarith
      · exact he
      · have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hg
        rw [Real.rpow_one] at this; linarith
    refine ⟨?_, hx⟩
    by_contra hk
    have hninj : ¬ Function.Injective (fun s : ZMod N => k * s) := by
      intro hinj
      obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.mp hinj) 1
      exact hk (IsUnit.of_mul_eq_one v hv)
    unfold Function.Injective at hninj
    push Not at hninj
    obtain ⟨s, t, hst, hne⟩ := hninj
    have := h (mk s 1 one_pos) (mk t 1 one_pos)
    have hz : cm (mk s 1 one_pos) (mk t 1 one_pos) = (zero : HNum N) := by simp [cm, hne]
    rw [hz] at this
    simp only [epow] at this
    rw [show k * s = k * t from hst] at this
    simp [cm] at this
  · rintro ⟨hk, rfl⟩ a b
    rw [epow_one]
    have := act_cm hk.unit a b
    rwa [IsUnit.unit_spec] at this

/-! ## Nine rays: `η` is a convention

On nine rays the sign of `η` is 1, the signs of `−1` and `|1` are 3 and 6, and `−η`, `|η` are 4 and 7. -/

/-- **A symmetry that fixes the original rays and moves `η`**: multiplying signs by 4 fixes `+`, `−`, `|` and
sends `η ↦ −η ↦ |η ↦ η`. So which cube root of `−1` is called `η` is a convention, as `i` is. -/
theorem eta_conjugate :
    IsAut (act (4 : ZMod 9) : HNum 9 → HNum 9) ∧ (∀ s : ZMod 9, 3 ∣ s.val → (4 : ZMod 9) * s = s) ∧
      (4 : ZMod 9) * 1 = 4 ∧ (4 : ZMod 9) * 4 = 7 ∧ (4 : ZMod 9) * 7 = 1 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  have hu : IsUnit (4 : ZMod 9) := IsUnit.of_mul_eq_one 7 (by decide)
  have := act_isAut hu.unit
  rwa [IsUnit.unit_spec] at this

/-- **The nine signs fall into three classes under the symmetries**: `+` alone, `−` and `|` (exchanged by the
mirror), and the six new signs. Two signs are exchanged by some symmetry exactly when they first appear at the
same level of the tower. -/
theorem orbits_nine (s t : ZMod 9) :
    (∃ u : (ZMod 9)ˣ, (u : ZMod 9) * s = t) ↔ ((s = 0 ↔ t = 0) ∧ (3 * s = 0 ↔ 3 * t = 0)) := by
  revert s t; decide

/-- Three rays: two symmetries (the identity and the mirror). -/
theorem card_three : Nat.card (autGroup (N := 3)) = 2 := by
  rw [← Nat.card_congr autEquivUnits.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rfl

/-- Level `n` of the tower (`3ⁿ` rays): `2 · 3ⁿ⁻¹` symmetries. -/
theorem card_tower (n : ℕ) (hn : 0 < n) :
    haveI : NeZero (3 ^ n) := ⟨by positivity⟩
    Nat.card (autGroup (N := 3 ^ n)) = 2 * 3 ^ (n - 1) := by
  have : NeZero (3 ^ n) := ⟨by positivity⟩
  rw [← Nat.card_congr autEquivUnits.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_three hn]
  ring

/-- Doubling (the Frobenius at `2`) has order `54` on the `81` signs of level `4`: its powers are all
`54` symmetries of that level, since `card_tower` gives `2 · 3³ = 54`. -/
theorem two_generates_81 : orderOf (2 : ZMod 81) = 54 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

end Hedgehog

#print axioms Hedgehog.autEquivGal
#print axioms Hedgehog.card_tower
#print axioms Hedgehog.epow_cm_iff
#print axioms Hedgehog.eta_conjugate
#print axioms Hedgehog.orbits_nine
#print axioms Hedgehog.two_generates_81
