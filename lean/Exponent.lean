/-
  Exponent.lean -- what happens when you raise a pleccative number to a pleccative power.
  ==========================================================================

  §1  Inside the Plane: a base b can be raised to every Plane power, obeying b^(x+y) = b^x · b^y,
      only if b is a unit (size 1).  In particular 2^(|1) is not a Plane number.
  §2  The Plane already holds √-3 = |1 - |²1.  Add the real line and you get every complex number:
      ℂ = ℝ + ℝ·|1, and i = (|1 - |²1)/√3.
  §3  The three arms' powers multiply to 1:  e^z · e^(|z) · e^(|²z) = 1,  and so
      2 · 2^(|1) · 2^(|²1) = 1, with |2^(|1)|² = 1/2.
  §4  The three-term "trig functions" built from the arms satisfy the cubic Pythagoras
      F0³ + F1³ + F2³ - 3·F0·F1·F2 = 1  (the circulant / recipe-norm identity).

  The axial system half (no exponential at all) is `Axial.no_exponential` in Axial.lean.
  Self-contained: §1 repeats the few Plane definitions it needs.  No `sorry`, no new axioms.
-/
import Mathlib

namespace PlecExp

/-! ## §1  Exponents inside the Plane -/

/-- A Plane number a + b·ω (ω = |1), as in Plane.lean. -/
@[ext] structure P where
  a : ℤ
  b : ℤ
deriving DecidableEq

def add (x y : P) : P := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : P) : P := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def N (x : P) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2
def zero : P := ⟨0, 0⟩
def one : P := ⟨1, 0⟩
def ω : P := ⟨0, 1⟩

theorem N_mul (x y : P) : N (mul x y) = N x * N y := by simp only [N, mul]; ring

theorem N_nonneg (x : P) : 0 ≤ N x := by
  simp only [N]; nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]

/-- one step along each of the three arms: 1 + |1 + |²1 = 0. -/
theorem arms_cancel : add (add one ω) (mul ω ω) = zero := by decide

/-- **Only units have Plane powers.**  If E sends sums to products (E(x+y) = E x · E y) and
    E 1 = b ≠ 0, then b has size 1.  Reason: E 0 = E 1 · E |1 · E |²1 has size 1, so
    N b divides 1. -/
theorem only_units (E : P → P) (b : P) (hadd : ∀ x y, E (add x y) = mul (E x) (E y))
    (h1 : E one = b) (hb : N b ≠ 0) : N b = 1 := by
  have h00 : N (E zero) = N (E zero) * N (E zero) := by
    rw [← N_mul, ← hadd, show add zero zero = zero by decide]
  have h10 : N b = N b * N (E zero) := by
    rw [← h1, ← N_mul, ← hadd, show add one zero = one by decide]
  have hsum : N (E zero) = N b * (N (E ω) * N (E (mul ω ω))) := by
    rw [← arms_cancel, hadd, hadd, N_mul, N_mul, h1]; ring
  have hE0 : N (E zero) = 1 := by
    have hq : N (E zero) * (N (E zero) - 1) = 0 := by linear_combination -h00
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd (by rw [h10, h, mul_zero]) hb
    · linarith
  have := hsum; rw [hE0] at this
  exact Int.eq_one_of_mul_eq_one_right (N_nonneg b) this.symm

/-- In particular **2^(|1) is not a Plane number**: no rule E with E(x+y) = E x · E y and E 1 = 2. -/
theorem no_two_pow (E : P → P) (hadd : ∀ x y, E (add x y) = mul (E x) (E y))
    (h1 : E one = ⟨2, 0⟩) : False := by
  have := only_units E ⟨2, 0⟩ hadd h1 (by decide)
  simp [N] at this

/-- Turning by |1 is additive, so `x ↦ E(|1·x)` is again an exponential. -/
theorem mul_ω_add (x y : P) : mul ω (add x y) = add (mul ω x) (mul ω y) := by
  ext <;> simp only [mul, add, ω] <;> ring

/-- **Every Plane-valued exponential is built from signs**: both E 1 and E |1 have size 1, so
    (the lattice being ℤ·1 + ℤ·|1) E(a + b·|1) = (E 1)^a (E |1)^b with E 1, E |1 among the six signs. -/
theorem exponential_values_are_signs (E : P → P) (hadd : ∀ x y, E (add x y) = mul (E x) (E y))
    (h1 : N (E one) ≠ 0) (hω : N (E ω) ≠ 0) : N (E one) = 1 ∧ N (E ω) = 1 := by
  refine ⟨only_units E _ hadd rfl h1, ?_⟩
  have hadd' : ∀ x y, E (mul ω (add x y)) = mul (E (mul ω x)) (E (mul ω y)) := by
    intro x y; rw [mul_ω_add, hadd]
  have := only_units (fun x => E (mul ω x)) (E ω) hadd' (by simp only [show mul ω one = ω by decide]) hω
  exact this

/-! ## §2  The Plane inside ℂ, and ℂ from the Plane plus ℝ -/

open Complex

/-- |1 = ω = -1/2 + (√3/2) i. -/
noncomputable def w : ℂ := -1 / 2 + (Real.sqrt 3 / 2) * I

lemma sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem w_rel : w ^ 2 + w + 1 = 0 := by
  unfold w; linear_combination (I ^ 2 / 4) * sqrt3_sq + (3 / 4) * I_sq

theorem w_cube : w ^ 3 = 1 := by linear_combination (w - 1) * w_rel

/-- |1 - |²1 squares to -3: the Plane already holds √-3. -/
theorem sqrt_neg_three : (w - w ^ 2) ^ 2 = -3 := by
  linear_combination (w ^ 2 - 3 * w + 3) * w_rel

theorem two_w_add_one : 2 * w + 1 = Real.sqrt 3 * I := by unfold w; ring

/-- **i from the Plane**: i = (|1 - |²1)/√3. -/
theorem I_from_plane : I = (w - w ^ 2) / Real.sqrt 3 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  rw [eq_div_iff h3]; linear_combination w_rel - two_w_add_one

/-- **ℂ = ℝ + ℝ·|1**: every complex number is s + t·|1 with s, t real. -/
theorem complex_eq_real_plane (z : ℂ) : ∃ s t : ℝ, z = s + t * w := by
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  refine ⟨z.re + z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3, ?_⟩
  apply Complex.ext <;> simp [w] <;> field_simp <;> ring_nf

/-! ## §3  Powers along the three arms -/

/-- **The three arms' powers multiply to 1.** -/
theorem three_arms (z : ℂ) : exp z * exp (w * z) * exp (w ^ 2 * z) = 1 := by
  rw [← exp_add, ← exp_add, show z + w * z + w ^ 2 * z = 0 by linear_combination z * w_rel]
  exact exp_zero

/-- 2 · 2^(|1) · 2^(|²1) = 1 (principal powers). -/
theorem two_pow_arms : (2 : ℂ) * 2 ^ w * 2 ^ (w ^ 2) = 1 := by
  have h := three_arms (log 2)
  rw [exp_log two_ne_zero] at h
  rw [cpow_def_of_ne_zero two_ne_zero, cpow_def_of_ne_zero two_ne_zero,
    mul_comm (log 2) w, mul_comm (log 2) (w ^ 2)]
  exact h

/-- |2^(|1)|² = 1/2: the size of 2^(|1) is 1/√2. -/
theorem norm_two_pow_w : ‖(2 : ℂ) ^ w‖ ^ 2 = 1 / 2 := by
  have hl : log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [ofReal_log (by norm_num)]; norm_num
  have hre : (((Real.log 2 : ℝ) : ℂ) * w).re = -(Real.log 2) / 2 := by
    have hwre : w.re = -1 / 2 := by simp [w]
    rw [mul_re, ofReal_re, ofReal_im, hwre]; ring
  rw [cpow_def_of_ne_zero two_ne_zero, norm_exp, hl, hre, sq, ← Real.exp_add,
    show -(Real.log 2) / 2 + -(Real.log 2) / 2 = -Real.log 2 by ring, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

/-! ## §4  The cubic Pythagoras -/

/-- The recipe norm: a³ + b³ + c³ - 3abc factors over the three turns. -/
theorem circulant (a b c : ℂ) :
    a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c
      = (a + b + c) * (a + w * b + w ^ 2 * c) * (a + w ^ 2 * b + w * c) := by
  linear_combination
    (-(a + b + c) * (a * b + a * c + b ^ 2 * w - b ^ 2 + b * c * w ^ 2 - b * c * w + b * c
      + c ^ 2 * w - c ^ 2)) * w_rel

/-- The three-term analogues of cosh and sinh: F0 = Σ z^(3n)/(3n)!, F1 = Σ z^(3n+1)/(3n+1)!,
    F2 = Σ z^(3n+2)/(3n+2)!, written via the three arms' exponentials. -/
noncomputable def F0 (z : ℂ) : ℂ := (exp z + exp (w * z) + exp (w ^ 2 * z)) / 3
noncomputable def F1 (z : ℂ) : ℂ := (exp z + w ^ 2 * exp (w * z) + w * exp (w ^ 2 * z)) / 3
noncomputable def F2 (z : ℂ) : ℂ := (exp z + w * exp (w * z) + w ^ 2 * exp (w ^ 2 * z)) / 3

/-- **Cubic Pythagoras**: F0³ + F1³ + F2³ - 3·F0·F1·F2 = 1, the analogue of cosh² - sinh² = 1. -/
theorem cubic_pythagoras (z : ℂ) :
    F0 z ^ 3 + F1 z ^ 3 + F2 z ^ 3 - 3 * F0 z * F1 z * F2 z = 1 := by
  set E0 := exp z; set E1 := exp (w * z); set E2 := exp (w ^ 2 * z)
  have s0 : F0 z + F1 z + F2 z = E0 := by
    simp only [F0, F1, F2]; linear_combination ((E1 + E2) / 3) * w_rel
  have s1 : F0 z + w * F1 z + w ^ 2 * F2 z = E1 := by
    simp only [F0, F1, F2]
    linear_combination ((E0 + 2 * E1 * w - 2 * E1 + E2 * w ^ 2 - E2 * w + E2) / 3) * w_rel
  have s2 : F0 z + w ^ 2 * F1 z + w * F2 z = E2 := by
    simp only [F0, F1, F2]
    linear_combination ((E0 + E1 * w ^ 2 - E1 * w + E1 + 2 * E2 * w - 2 * E2) / 3) * w_rel
  rw [circulant, s0, s1, s2]; exact three_arms z

end PlecExp

#print axioms PlecExp.only_units
#print axioms PlecExp.no_two_pow
#print axioms PlecExp.exponential_values_are_signs
#print axioms PlecExp.I_from_plane
#print axioms PlecExp.complex_eq_real_plane
#print axioms PlecExp.two_pow_arms
#print axioms PlecExp.norm_two_pow_w
#print axioms PlecExp.cubic_pythagoras
