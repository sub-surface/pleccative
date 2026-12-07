/-
  Plane.lean -- the plane system: pleccative integers ℤ[ω], where you compute.
  ==========================================================================

  A number is a pair of ordinary integers (a, b), read as a + b·ω, where ω = |1 is a third of a
  turn.  The operations and the decision procedures are computable, and equality is decidable;
  some existence proofs (division with remainder, the splitting of primes) use classical logic,
  as `lean-output.txt` records.

  §1-§11  the operations, the laws, signs, size, units, division with remainder, Euclid,
          primes, order, Fermat for cubes, powers (built from scratch)
  §12     the colour of a remainder mod p (the cubic residue symbol)

  The arms system (◎ = add360) and the no-go theorems are in Axial.lean.
  Companion to planar.typ (and the archived foundations note and plane cheat sheet in archive/).  No `sorry`, no new axioms.
-/
import Mathlib

namespace Plec

/-- A pleccative integer `a + b·ω`.  The community's recipe ⟨a, b, c⟩ is `a + b·ω + c·ω²`,
which is the pair `(a - c, b - c)` (see `recipe`). -/
@[ext] structure P where
  a : ℤ
  b : ℤ
deriving DecidableEq, Repr

/-! ## 1. The operations -/

instance : Zero P := ⟨⟨0, 0⟩⟩
instance : One P := ⟨⟨1, 0⟩⟩
instance : Add P := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg P := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub P := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
/-- `(a + bω)(c + dω) = ac + (ad + bc)ω + bd·ω²`, and `ω² = -1 - ω`. -/
instance : Mul P := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

@[simp] lemma zero_a : (0 : P).a = 0 := rfl
@[simp] lemma zero_b : (0 : P).b = 0 := rfl
@[simp] lemma one_a : (1 : P).a = 1 := rfl
@[simp] lemma one_b : (1 : P).b = 0 := rfl
@[simp] lemma add_a (x y : P) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : P) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : P) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : P) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : P) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : P) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : P) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] lemma mul_b (x y : P) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

/-- `ω`, written `|1` in the community notation: the green arm, a third of a turn. -/
def ω : P := ⟨0, 1⟩
@[simp] lemma ω_a : ω.a = 0 := rfl
@[simp] lemma ω_b : ω.b = 1 := rfl

/-- The community's colour recipe ⟨a, b, c⟩ = a steps red, b steps green, c steps blue. -/
def recipe (a b c : ℤ) : P := ⟨a - c, b - c⟩

/-- The mirror image (complex conjugate): swap green and blue. -/
def mirror (x : P) : P := ⟨x.a - x.b, -x.b⟩

/-- The norm: the square of the distance from 0. -/
def norm (x : P) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2

/-! ## 2. The ten laws of arithmetic

Each law is a one-line consequence of the definitions: compare both coordinates. -/

section laws
variable (x y z : P)
theorem add_assoc' : (x + y) + z = x + (y + z) := by ext <;> simp <;> ring
theorem add_comm' : x + y = y + x := by ext <;> simp <;> ring
theorem zero_add' : 0 + x = x := by ext <;> simp
theorem add_neg' : x + -x = 0 := by ext <;> simp
theorem mul_assoc' : (x * y) * z = x * (y * z) := by ext <;> simp <;> ring
theorem mul_comm' : x * y = y * x := by ext <;> simp <;> ring
theorem one_mul' : 1 * x = x := by ext <;> simp
theorem left_distrib' : x * (y + z) = x * y + x * z := by ext <;> simp <;> ring
theorem right_distrib' : (x + y) * z = x * z + y * z := by ext <;> simp <;> ring
end laws

/-- So the pleccative integers form a commutative ring, and every identity of school algebra
(the binomial theorem, difference of squares, …) holds for them. -/
instance : CommRing P where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero x := by ext <;> simp
  add_comm := add_comm'
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one x := by ext <;> simp
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  mul_comm := mul_comm'
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨n, 0⟩
  natCast_zero := by ext <;> rfl
  natCast_succ n := by ext <;> simp
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by
    show (⟨Int.negSucc n, 0⟩ : P) = -(⟨((n + 1 : ℕ) : ℤ), 0⟩ : P)
    ext <;> simp [Int.negSucc_eq]

/-! ## 3. Signs are turns -/

theorem ω_cube : ω * ω * ω = 1 := by decide
theorem one_add_ω_add_ω_sq : 1 + ω + ω * ω = 0 := by decide
/-- The honest minus one is green plus blue: `-1 = |1 + |²1`. -/
theorem neg_one_eq : (-1 : P) = ω + ω * ω := by decide
/-- The drawing's "negative" arm `|²1` squares to `|1`, not to `+1`. -/
theorem blue_sq : (ω * ω) * (ω * ω) = ω := by decide
/-- The honest minus one squares to `+1`. -/
theorem neg_one_sq : (ω + ω * ω) * (ω + ω * ω) = 1 := by decide
/-- Triplication: multiplying by `|1` moves every colour one arm round. -/
theorem triplication (a b c : ℤ) : ω * recipe a b c = recipe c a b := by
  ext <;> simp [recipe]
/-- **Recipes multiply by "sizes multiply, turns add".**  Colour `i` times colour `j` lands on colour
`i + j` (mod 3).  This is the bridge to `Axial.mul`: the axial system's `×` is the Plane's `×`, restricted to
the three rays.  Recipes also add colour by colour (`recipe_add`). -/
theorem recipe_mul (a b c d e f : ℤ) :
    recipe a b c * recipe d e f
      = recipe (a * d + b * f + c * e) (a * e + b * d + c * f) (a * f + b * e + c * d) := by
  ext <;> simp [recipe] <;> ring

theorem recipe_add (a b c d e f : ℤ) :
    recipe a b c + recipe d e f = recipe (a + d) (b + e) (c + f) := by
  ext <;> simp [recipe] <;> ring
/-- Adding one step of each colour changes nothing. -/
theorem recipe_shift (a b c : ℤ) : recipe (a + 1) (b + 1) (c + 1) = recipe a b c := by
  ext <;> simp [recipe]
/-- `√-3` is a pleccative integer. -/
theorem sqrt_neg_three : (⟨1, 2⟩ : P) * ⟨1, 2⟩ = -3 := by decide

/-! ## 4. Size: norm and mirror -/

@[simp] lemma mirror_a (x : P) : (mirror x).a = x.a - x.b := rfl
@[simp] lemma mirror_b (x : P) : (mirror x).b = -x.b := rfl

/-- A number times its mirror image lands on the red arm, at its norm. -/
theorem mul_mirror (x : P) : x * mirror x = ⟨norm x, 0⟩ := by
  ext <;> simp [norm] <;> ring

theorem norm_mul (x y : P) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]; ring

theorem norm_mirror (x : P) : norm (mirror x) = norm x := by
  simp only [norm, mirror_a, mirror_b]; ring

/-- `4·N(a + bω) = (2a - b)² + 3b²`: the norm is a sum of squares in disguise. -/
theorem four_norm (x : P) : 4 * norm x = (2 * x.a - x.b) ^ 2 + 3 * x.b ^ 2 := by
  simp only [norm]; ring

theorem norm_nonneg (x : P) : 0 ≤ norm x := by
  have := four_norm x; nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]

theorem norm_eq_zero {x : P} : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_norm x
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by rw [hb] at h4; nlinarith [sq_nonneg x.a]
    ext <;> simp [ha, hb]
  · rintro rfl; simp [norm]

/-! ## 5. Units: the six signs of size one -/

/-- The numbers of norm one are exactly the six units `±1, ±ω, ±ω²`. -/
theorem norm_eq_one_iff (x : P) :
    norm x = 1 ↔ x ∈ ({⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩} : Finset P) := by
  constructor
  · intro h
    have h4 := four_norm x
    have hb : x.b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x.a - x.b)]
    have hb1 : -1 ≤ x.b ∧ x.b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x.b + 1), sq_nonneg (x.b - 1)]
    have ha : (2 * x.a - x.b) ^ 2 ≤ 4 := by nlinarith [sq_nonneg x.b]
    have ha1 : -1 ≤ x.a ∧ x.a ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (2 * x.a - x.b - 2), sq_nonneg (2 * x.a - x.b + 2)]
    obtain ⟨a, b⟩ := x
    simp only at hb1 ha1 h
    obtain ⟨hb1, hb2⟩ := hb1; obtain ⟨ha1, ha2⟩ := ha1
    interval_cases a <;> interval_cases b <;> simp_all [norm]
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Being invertible is the same as having norm one. -/
theorem isUnit_iff_norm_one (x : P) : IsUnit x ↔ norm x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := congrArg norm u.mul_inv
    rw [norm_mul] at h
    have h1 : norm (1 : P) = 1 := by decide
    rw [h1] at h
    have := norm_nonneg (u : P); have := norm_nonneg (↑u⁻¹ : P)
    exact Int.eq_one_of_mul_eq_one_right (norm_nonneg _) h
  · intro h
    have e : x * mirror x = 1 := by rw [mul_mirror, h]; rfl
    exact ⟨⟨x, mirror x, e, by rw [mul_comm]; exact e⟩, rfl⟩

/-! ## 6. Division with remainder (the quotient is computed by rounding)

To divide `x` by `y`, multiply by the mirror of `y`, divide both coordinates by the norm `n`,
and round to the nearest integer.  The remainder is always smaller than `y`. -/

/-- Rounding `u / n` to the nearest integer (for `n > 0`). -/
def rnd (u n : ℤ) : ℤ := (2 * u + n) / (2 * n)

lemma rnd_spec (u n : ℤ) (hn : 0 < n) : -n ≤ 2 * (u - n * rnd u n) ∧ 2 * (u - n * rnd u n) ≤ n := by
  have h2n : (0 : ℤ) < 2 * n := by linarith
  have e := Int.mul_ediv_add_emod (2 * u + n) (2 * n)
  have m0 := Int.emod_nonneg (2 * u + n) h2n.ne'
  have m1 := Int.emod_lt_of_pos (2 * u + n) h2n
  unfold rnd
  constructor <;> nlinarith

/-- The quotient. -/
def quo (x y : P) : P :=
  let z := x * mirror y
  ⟨rnd z.a (norm y), rnd z.b (norm y)⟩

/-- **Division with remainder.**  For `y ≠ 0`, `x = y·q + r` with `N(r) < N(y)`. -/
theorem div_rem (x y : P) (hy : y ≠ 0) :
    x = y * quo x y + (x - y * quo x y) ∧ norm (x - y * quo x y) < norm y := by
  refine ⟨by ring, ?_⟩
  set n := norm y with hn_def
  have hn : 0 < n := lt_of_le_of_ne (norm_nonneg y) (fun h => hy (norm_eq_zero.mp h.symm))
  set q := quo x y
  set r := x - y * q
  set s := (x * mirror y).a - n * q.a with hs
  set t := (x * mirror y).b - n * q.b with ht
  -- r · mirror(y) = x · mirror(y) - n·q, whose coordinates are the rounding errors s, t
  have hr : r * mirror y = ⟨s, t⟩ := by
    have : y * mirror y = ⟨n, 0⟩ := mul_mirror y
    have e : r * mirror y = x * mirror y - q * (y * mirror y) := by simp only [r]; ring
    rw [e, this]; ext <;> simp [s, t] <;> ring
  have hs' : s = (x * mirror y).a - n * rnd (x * mirror y).a n := rfl
  have ht' : t = (x * mirror y).b - n * rnd (x * mirror y).b n := rfl
  obtain ⟨s1, s2⟩ := rnd_spec (x * mirror y).a n hn
  obtain ⟨t1, t2⟩ := rnd_spec (x * mirror y).b n hn
  rw [← hs'] at s1 s2; rw [← ht'] at t1 t2
  have key0 : norm r * n = norm (r * mirror y) := by rw [norm_mul, norm_mirror]
  rw [hr] at key0
  have key : norm r * n = s ^ 2 - s * t + t ^ 2 := key0
  -- 4(s² - st + t²) ≤ 3n² < 4n², so N(r)·n < n²
  have hbound : 4 * (s ^ 2 - s * t + t ^ 2) ≤ 3 * n ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ n + 2 * s) (by linarith : (0 : ℤ) ≤ n - 2 * t),
      mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * s) (by linarith : (0 : ℤ) ≤ n + 2 * t),
      mul_nonneg (by linarith : (0 : ℤ) ≤ n + 2 * s) (by linarith : (0 : ℤ) ≤ n - 2 * s),
      mul_nonneg (by linarith : (0 : ℤ) ≤ n + 2 * t) (by linarith : (0 : ℤ) ≤ n - 2 * t)]
  have : norm r * n < n * n := by nlinarith [mul_pos hn hn]
  exact lt_of_mul_lt_mul_right this hn.le

/-! ## 7. Euclid, Bézout and unique factorisation

Division with remainder makes the pleccative integers a Euclidean domain, with "smaller" meaning
"smaller norm".  Mathlib's general theory then turns our division into Euclid's algorithm,
Bézout's identity and unique factorisation. -/

/-- The size order is well-founded: there is no endless chain of smaller and smaller numbers. -/
theorem size_wf : WellFounded (fun x y : P => norm x < norm y) := by
  refine Subrelation.wf ?_ (measure fun x : P => (norm x).toNat).wf
  intro x y h
  show (norm x).toNat < (norm y).toNat
  have := norm_nonneg x
  omega

instance : Nontrivial P := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors P where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have h' := congrArg norm h
    rw [norm_mul, show norm (0 : P) = 0 by decide] at h'
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact Or.inl (norm_eq_zero.mp h0)
    · exact Or.inr (norm_eq_zero.mp h0)

instance : IsDomain P := NoZeroDivisors.to_isDomain P

lemma one_le_norm {y : P} (hy : y ≠ 0) : 1 ≤ norm y := by
  have h0 := norm_nonneg y
  have h1 : norm y ≠ 0 := fun h => hy (norm_eq_zero.mp h)
  omega

instance : EuclideanDomain P :=
  { (inferInstance : CommRing P), (inferInstance : Nontrivial P) with
    quotient := quo
    quotient_zero := fun x => by ext <;> simp [quo, rnd, norm]
    remainder := fun x y => x - y * quo x y
    quotient_mul_add_remainder_eq := fun x y => by ring
    r := fun x y => norm x < norm y
    r_wellFounded := size_wf
    remainder_lt := fun x y hy => (div_rem x y hy).2
    mul_left_not_lt := fun x y hy => by
      simp only [not_lt]
      rw [norm_mul]
      have := one_le_norm hy
      nlinarith [norm_nonneg x] }

/-- **Bézout.** Euclid's algorithm, run with our division, finds `s` and `t` with `gcd = s·x + t·y`. -/
theorem bezout (x y : P) :
    EuclideanDomain.gcd x y = x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y :=
  EuclideanDomain.gcd_eq_gcd_ab x y

/-- **Unique factorisation**, from our own division with remainder. -/
instance : UniqueFactorizationMonoid P := inferInstance

/-! ## 8. Primes -/

/-- No norm leaves remainder 2 on division by 3. -/
theorem norm_mod_three (x : P) : norm x % 3 ≠ 2 := by
  intro hx
  have h : ∀ a b : ZMod 3, a ^ 2 - a * b + b ^ 2 ≠ 2 := by decide
  have hc : ((norm x : ℤ) : ZMod 3) = ((2 : ℤ) : ZMod 3) := by
    rw [ZMod.intCast_eq_intCast_iff']; simpa using hx
  push_cast [norm] at hc
  exact h _ _ hc

/-- So an ordinary prime `p ≡ 2 (mod 3)` is never a norm: it cannot split, and stays prime on its arm. -/
theorem inert (p : ℤ) (hp : p % 3 = 2) (x : P) : norm x ≠ p := by
  intro h; exact norm_mod_three x (h ▸ hp)

/-- Primes `p ≡ 1 (mod 3)` split into two mirror-image primes: `7 = (3 + ω)(2 - ω)`. -/
example : (⟨3, 1⟩ : P) * mirror ⟨3, 1⟩ = 7 := by decide
example : norm ⟨3, 1⟩ = 7 := by decide
/-- `3` is a unit times the square of `1 - ω`. -/
example : (⟨1, -1⟩ : P) * ⟨1, -1⟩ * (-(ω * ω)) = 3 := by decide

lemma intCast_eq (k : ℤ) : (k : P) = ⟨k, 0⟩ := rfl

/-- A multiple of an ordinary integer `p` has both coordinates divisible by `p`. -/
lemma dvd_coords {p : ℤ} {x : P} (h : (p : P) ∣ x) : p ∣ x.a ∧ p ∣ x.b := by
  obtain ⟨z, rfl⟩ := h
  rw [intCast_eq]
  exact ⟨⟨z.a, by simp⟩, ⟨z.b, by simp⟩⟩

/-- **Splitting.** Every prime `p ≡ 1 (mod 3)` is a norm `a² − ab + b²`.

The proof is the classical one.  Mod `p` there is a cube root of unity `n ≠ 1` (the units mod `p`
form a group of order `p − 1`, divisible by 3), so `p` divides `n² + n + 1 = N(n + 1 + ω)` without
dividing `n + 1 + ω`.  So `p` is not a pleccative prime, and by unique factorisation it splits as
`p = α·β` with neither a unit; then `N(α)·N(β) = p²` forces `N(α) = p`. -/
theorem split (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) : ∃ x : P, norm x = p := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- a cube root of unity mod p
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have g3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have g1 : g ≠ 1 := by intro h; rw [h, orderOf_one] at hg; norm_num at hg
  set n : ZMod p := (g : ZMod p)
  have n3 : n ^ 3 = 1 := by simp only [n]; rw [← Units.val_pow_eq_pow_val, g3, Units.val_one]
  have n1 : n - 1 ≠ 0 := by
    intro h; apply g1; ext; simpa [n, sub_eq_zero] using h
  have hn : n ^ 2 + n + 1 = 0 := by
    have : (n - 1) * (n ^ 2 + n + 1) = 0 := by rw [← sub_eq_zero.mpr n3]; ring
    exact (mul_eq_zero.mp this).resolve_left n1
  -- lift to an integer m with p ∣ m² + m + 1
  set m : ℤ := (n.val : ℤ)
  have hdvd : (p : ℤ) ∣ m ^ 2 + m + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [m]
    rw [ZMod.natCast_zmod_val]; exact hn
  obtain ⟨k, hk⟩ := hdvd
  set x : P := ⟨m + 1, 1⟩
  have hnx : norm x = m ^ 2 + m + 1 := by simp only [norm, x]; ring
  -- p divides x · mirror x but neither factor
  have hprod : ((p : ℤ) : P) ∣ x * mirror x := by
    refine ⟨⟨k, 0⟩, ?_⟩
    rw [mul_mirror, hnx, hk, intCast_eq]; ext <;> simp
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have nx : ¬ ((p : ℤ) : P) ∣ x := by
    intro h; obtain ⟨-, hb⟩ := dvd_coords h
    exact absurd (Int.eq_one_of_dvd_one (by omega) hb) (by omega)
  have nmx : ¬ ((p : ℤ) : P) ∣ mirror x := by
    intro h; obtain ⟨-, hb⟩ := dvd_coords h
    have : (p : ℤ) ∣ 1 := by simpa [x] using hb.neg_right
    exact absurd (Int.eq_one_of_dvd_one (by omega) this) (by omega)
  have hnotprime : ¬ Prime ((p : ℤ) : P) := fun hpr => (hpr.dvd_or_dvd hprod).elim nx nmx
  have hnotirr : ¬ Irreducible ((p : ℤ) : P) := fun hi =>
    hnotprime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi)
  have hnorm_p : norm ((p : ℤ) : P) = (p : ℤ) ^ 2 := by rw [intCast_eq]; simp [norm]
  have hnu : ¬ IsUnit ((p : ℤ) : P) := by
    rw [isUnit_iff_norm_one, hnorm_p]; nlinarith
  rw [irreducible_iff] at hnotirr
  push Not at hnotirr
  obtain ⟨α, β, hab, hα, hβ⟩ := hnotirr hnu
  rw [isUnit_iff_norm_one] at hα hβ
  have hN : norm α * norm β = (p : ℤ) ^ 2 := by rw [← norm_mul, ← hab, hnorm_p]
  have hα0 := norm_nonneg α
  have hβ0 := norm_nonneg β
  -- the norm of α divides p², so it is 1, p or p²
  have hdv : (norm α).toNat ∣ p ^ 2 := by
    refine ⟨(norm β).toNat, ?_⟩
    have : ((norm α).toNat : ℤ) * ((norm β).toNat : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hα0, Int.toNat_of_nonneg hβ0, hN]; push_cast; ring
    exact_mod_cast this.symm
  obtain ⟨i, hi, hiα⟩ := (Nat.dvd_prime_pow hp).mp hdv
  have hαi : norm α = (p : ℤ) ^ i := by
    rw [← Int.toNat_of_nonneg hα0, hiα]; push_cast; ring
  interval_cases i
  · exact absurd (by simpa using hαi) hα
  · exact ⟨α, by simpa using hαi⟩
  · exfalso; apply hβ
    have hp0 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
    rw [hαi] at hN
    nlinarith

/-! ## 9. Order

Order does three jobs in ordinary arithmetic, and the pleccative integers keep one of them.

* **Size.** Every nonempty set has an element of least norm, and each size level is finite.
  This is the well-ordering principle that Euclid's algorithm and every proof by descent use.
* **A positive half.** `ℤ` splits as `ℕ⁺`, `0` and `−ℕ⁺`; inversion `x ↦ −x` swaps the halves,
  and `ℕ⁺` is closed under `+` and `×`.  Here the six units play the part of `±1`, and no half
  is closed under both.
* **An ordered ring.** Impossible, because `−1 = (|1)² + (|²1)²` is a sum of squares. -/

/-- **Least norm.** Every nonempty set of pleccative integers has an element of least norm. -/
theorem least_norm (S : Set P) (h : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, norm x ≤ norm y := by
  obtain ⟨x, hx, hmin⟩ := size_wf.has_min S h
  exact ⟨x, hx, fun y hy => not_lt.mp (hmin y hy)⟩

/-- **Each size level is finite**: a number of norm at most `n` has both coordinates at most `|n| + 1`.
So listing numbers level by level, in any fixed order within a level, well-orders them like `ℕ`. -/
theorem finite_norm_le (n : ℤ) : {x : P | norm x ≤ n}.Finite := by
  set B : ℤ := |n| + 1
  have hB : ∀ x : P, norm x ≤ n → (-B ≤ x.a ∧ x.a ≤ B) ∧ (-B ≤ x.b ∧ x.b ≤ B) := by
    intro x hx
    have h1 : 4 * norm x = (2 * x.b - x.a) ^ 2 + 3 * x.a ^ 2 := by simp only [norm]; ring
    have h2 := four_norm x
    have hn : n ≤ |n| := le_abs_self n
    have hn0 : 0 ≤ |n| := abs_nonneg n
    have ha2 : 3 * x.a ^ 2 ≤ 4 * |n| := by linarith [sq_nonneg (2 * x.b - x.a)]
    have hb2 : 3 * x.b ^ 2 ≤ 4 * |n| := by linarith [sq_nonneg (2 * x.a - x.b)]
    have hB0 : 0 ≤ B := by positivity
    have hBB : 4 * |n| ≤ 3 * B ^ 2 := by simp only [B]; nlinarith [sq_nonneg |n|]
    exact ⟨abs_le_of_sq_le_sq' (by linarith) hB0, abs_le_of_sq_le_sq' (by linarith) hB0⟩
  refine Set.Finite.subset (((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).image
    (fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : P))) ?_
  intro x hx
  obtain ⟨ha, hb⟩ := hB x hx
  exact ⟨(x.a, x.b), ⟨ha, hb⟩, rfl⟩

/-- Minus one is the sum of the squares of the green and blue units. -/
theorem neg_one_sum_sq : (-1 : P) = ω * ω + (ω * ω) * (ω * ω) := by decide

/-- **No ordered ring.** Call a set of numbers "positive" if it is closed under `+` and `×` and
contains `x` or `−x` for every `x ≠ 0`.  Then both `1` and `−1` are positive: squares are positive,
and `−1` is a sum of squares.  So "positive" cannot split the numbers into two sides. -/
theorem no_ring_order (pos : P → Prop) (hadd : ∀ x y, pos x → pos y → pos (x + y))
    (hmul : ∀ x y, pos x → pos y → pos (x * y)) (htri : ∀ x, x ≠ 0 → pos x ∨ pos (-x)) :
    pos 1 ∧ pos (-1) := by
  have sq : ∀ x : P, x ≠ 0 → pos (x * x) := by
    intro x hx
    rcases htri x hx with h | h
    · exact hmul _ _ h h
    · have := hmul _ _ h h; rwa [neg_mul_neg] at this
  refine ⟨by simpa using sq 1 one_ne_zero, ?_⟩
  rw [neg_one_sum_sq]
  exact hadd _ _ (sq ω (by decide)) (sq (ω * ω) (by decide))

/-- The weaker form from the paper: "positive" cannot be unchanged by turning. -/
theorem no_turn_invariant_order (pos : P → Prop) (h1 : pos 1) (hω : ∀ x, pos x → pos (ω * x))
    (hadd : ∀ x y, pos x → pos y → pos (x + y)) : pos 0 := by
  have a := hω _ h1
  have b := hω _ a
  have := hadd _ _ (hadd _ _ h1 a) b
  rwa [mul_one, one_add_ω_add_ω_sq] at this

lemma unit_pow_six {u : P} (hu : IsUnit u) : u * u * u * u * u * u = 1 := by
  rw [isUnit_iff_norm_one, norm_eq_one_iff] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem no_sqrt_three (y : P) : y * y ≠ 3 := by
  intro h
  obtain ⟨a, b⟩ := y
  have ha := congrArg P.a h
  have hb := congrArg P.b h
  simp only [mul_a, mul_b] at ha hb
  change a * a - b * b = 3 at ha
  change a * b + b * a - b * b = 0 at hb
  have hb' : b * (2 * a - b) = 0 := by linarith
  rcases mul_eq_zero.mp hb' with h0 | h0
  · subst h0
    have h1 : a ≤ 1 := by nlinarith
    have h2 : -1 ≤ a := by nlinarith
    interval_cases a <;> omega
  · have : b = 2 * a := by linarith
    subst this; nlinarith [sq_nonneg a]

/-- **No positive half.** In `ℤ`, every nonzero number is `±1` times exactly one positive number,
and the positives are closed under `+` and `×`.  For pleccative integers there is no such set:
no choice of one number from each family of six associates `u·x` is closed under both `+` and `×`.
(The 60° sector is closed under `+`; the numbers `≡ 1 (mod 3)`, times powers of `1 − ω`, are closed
under `×`.)  The proof: such a set would contain `1`, hence `3 = 1 + 1 + 1`, and the square of the
chosen associate of `√−3`, which is a unit times `3`.  So `3` would be a square. -/
theorem no_positive_half (S : Set P) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hrep : ∀ x : P, x ≠ 0 → ∃! s, s ∈ S ∧ ∃ u : P, IsUnit u ∧ x = u * s) : False := by
  -- 1 ∈ S: the chosen associate of 1 is a unit, and its sixth power is 1
  obtain ⟨s, ⟨hs, u, -, e⟩, -⟩ := hrep 1 one_ne_zero
  have hsu : IsUnit s := by
    rw [isUnit_iff_norm_one]
    have h := congrArg norm e
    rw [norm_mul, show norm (1 : P) = 1 by decide] at h
    exact Int.eq_one_of_mul_eq_one_left (norm_nonneg _) h.symm
  have h1 : (1 : P) ∈ S := by
    have := hmul _ (hmul _ (hmul _ (hmul _ (hmul _ hs _ hs) _ hs) _ hs) _ hs) _ hs
    rwa [unit_pow_six hsu] at this
  have h3 : (3 : P) ∈ S := by
    have := hadd _ (hadd _ h1 _ h1) _ h1
    rwa [show (1 : P) + 1 + 1 = 3 by decide] at this
  -- the chosen associate y of √−3 = 1 + 2ω
  obtain ⟨y, ⟨hy, v, hv, ey⟩, -⟩ := hrep ⟨1, 2⟩ (by decide)
  have hyy : y * y ∈ S := hmul _ hy _ hy
  have e3 : (3 : P) = (-(v * v)) * (y * y) := by
    have : (⟨1, 2⟩ : P) * ⟨1, 2⟩ = -3 := by decide
    rw [ey] at this
    linear_combination this
  obtain ⟨w3, -, huniq⟩ := hrep 3 (by decide)
  have : y * y = 3 :=
    (huniq (y * y) ⟨hyy, -(v * v), (hv.mul hv).neg, e3⟩).trans
      (huniq 3 ⟨h3, 1, isUnit_one, (one_mul _).symm⟩).symm
  exact no_sqrt_three y this

/-! ## 10. Fermat's Last Theorem for cubes

Euler and Gauss proved it using exactly these numbers; Mathlib has the full proof. -/
theorem flt_three : FermatLastTheoremFor 3 := fermatLastTheoremThree

/-! ## 11. Powers

`x ^ n` is `x` multiplied by itself `n` times.  Because the pleccative integers form a
commutative ring, the school rules for powers hold; we state them here so they can be cited. -/

theorem pow_add_rule (x : P) (m n : ℕ) : x ^ (m + n) = x ^ m * x ^ n := pow_add x m n
theorem pow_mul_rule (x : P) (m n : ℕ) : x ^ (m * n) = (x ^ m) ^ n := pow_mul x m n
theorem mul_pow_rule (x y : P) (n : ℕ) : (x * y) ^ n = x ^ n * y ^ n := mul_pow x y n

/-- Sizes multiply under powers: `N(xⁿ) = N(x)ⁿ`. -/
theorem norm_pow (x : P) (n : ℕ) : norm (x ^ n) = norm x ^ n := by
  induction n with
  | zero => simp [norm]
  | succ n ih => rw [pow_succ, norm_mul, ih, pow_succ]

/-- Three thirds of a turn: `(|1)³ = 1`, and `(|²1)² = |1`. -/
example : ω ^ 3 = 1 := by decide
example : (ω ^ 2) ^ 2 = ω := by decide

/-- The sixth turn `1 + |1` (Euler's `e^{iπ/3}`): its square is `|1`, its cube is `-1`,
its sixth power is `1`. -/
example : (1 + ω) ^ 2 = ω := by decide
example : (1 + ω) ^ 3 = -1 := by decide
example : (1 + ω) ^ 6 = 1 := by decide

/-- `(9|5)² = ⟨56, 65, 0⟩`, i.e. the pair `(56, 65)`, of size `61² = 3721`. -/
example : (⟨9, 5⟩ : P) ^ 2 = ⟨56, 65⟩ := by decide
example : norm ((⟨9, 5⟩ : P) ^ 2) = 3721 := by decide

/-- `√−3 = |1 − |²1`: the pleccative integer whose square is `-3` (Euler's `i√3`). -/
example : (ω - ω ^ 2) ^ 2 = -3 := by decide

/-! ## 12. The colour of a remainder mod p

For a prime `p ≡ 1 (mod 3)` the map `x ↦ x^((p−1)/3)` sends every nonzero residue to a cube root
of unity: the three cube classes are three signs that multiply like `μ₃` (W2, W4, W5).
The no-go theorem (Axial.lean) says they cannot be closed under addition, and here is the witness:
`−1` is a cube, so `1` and `−1` share a sign but add to `0`. -/

/-- The pleccative sign of a residue: `x ↦ x^((p−1)/3)`. -/
def plecSign (p : ℕ) (x : ZMod p) : ZMod p := x ^ ((p - 1) / 3)

theorem plecSign_mul (p : ℕ) (x y : ZMod p) : plecSign p (x * y) = plecSign p x * plecSign p y :=
  mul_pow x y _

/-- Every sign is a cube root of unity. -/
theorem plecSign_cube {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) {x : ZMod p} (hx : x ≠ 0) :
    plecSign p x ^ 3 = 1 := by
  unfold plecSign
  rw [← pow_mul, Nat.div_mul_cancel (by omega)]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- `−1` has the positive sign (for odd `p ≡ 1 mod 3`, the exponent `(p−1)/3` is even). -/
theorem plecSign_neg_one {p : ℕ} (hp : p % 6 = 1) : plecSign p (-1) = 1 := by
  unfold plecSign
  obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 3 = 2 * k := ⟨(p - 1) / 6, by omega⟩
  rw [hk, pow_mul]; simp

/-- **The no-go theorem, mod p.** The pleccative signs mod `p` are not closed under addition. -/
theorem plec_rays_not_closed {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    ∃ x y : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ plecSign p x = plecSign p y ∧ x + y = 0 :=
  ⟨1, -1, one_ne_zero, neg_ne_zero.mpr one_ne_zero,
    by rw [plecSign_neg_one hp]; simp [plecSign], by ring⟩

/-- An instance worth seeing: mod 7 the signs of 1,…,6 are 1, 4, 2, 2, 4, 1 (here ω ≡ 2). -/
example : (List.range 6).map (fun i => plecSign 7 ((i + 1 : ℕ) : ZMod 7)) = [1, 4, 2, 2, 4, 1] := by
  decide


/-- **−1 is not a square in the Plane** (although −3 = (ω − ω²)² is). -/
theorem neg_one_not_square (y : P) : y * y ≠ -1 := by
  intro h
  obtain ⟨a, b⟩ := y
  have ha := congrArg P.a h
  have hb := congrArg P.b h
  simp only [mul_a, mul_b] at ha hb
  change a * a - b * b = -1 at ha
  change a * b + b * a - b * b = 0 at hb
  have hb' : b * (2 * a - b) = 0 := by linarith
  rcases mul_eq_zero.mp hb' with h0 | h0
  · subst h0; nlinarith [sq_nonneg a]
  · have hb2 : b = 2 * a := by linarith
    subst hb2
    have : (3 : ℤ) ∣ 1 := ⟨a * a, by linear_combination ha⟩
    norm_num at this

end Plec

#print axioms Plec.neg_one_not_square
