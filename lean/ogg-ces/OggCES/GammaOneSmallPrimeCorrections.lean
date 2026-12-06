import OggCES.GammaOneMonicPrimeRadical
import OggCES.GammaOneAuxiliaryFourier
import OggCES.GammaOneCubicYangUnit

/-! # The quadratic and cubic rational corrections on X₁(p) -/

noncomputable section
namespace OggCES.J1.Yang

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal

private theorem zero_pattern_of_exponents {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]
    (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) (div : ∀ i, (ℓ:ℤ) ∣ m i) :
    ∀ n > 0, Fourier.pattern N ℓ (.ofMul (rationalFunction N odd m h)) n = 0 := by
  intro n pos
  rw [rationalFunction_pattern_at _ _ odd m h pos]
  split_ifs with dvd
  · rfl
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (div _)

variable {p : ℕ} [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "I" => rationalFunctionHom F

/-- Lemma ustar(c). The exact quotient of j(pz)−1728 by E₁¹⁶E₂⁻⁴
is a square in the rational function field. -/
theorem star_rational_square (large : 5 ≤ p) :
    let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    let u := rationalFunction p odd starExponent (star_lattice large)
    ∃ h : Fˣ, dilatedCoordinate p-1728 = u.val*h.val^2 := by
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let u := rationalFunction p odd starExponent (star_lattice large)
  obtain ⟨_, _, ord, lead⟩ := dilatedCoordinate_leading_terms p
  have nz : dilatedCoordinate p-1728 ≠ 0 := fun h ↦
    (HahnSeries.leadingCoeff_ne_zero.mp (lead ▸ one_ne_zero)) (congrArg Subtype.val h)
  let a : Fˣ := Units.mk0 _ nz
  have dv : (2:ℤ) ∣ (infinityPlace p).ord (I a.val) - (infinityPlace p).ord (I u.val) := by
    rw [rational_infinity_order, star_infinity_order large odd]
    change (2:ℤ) ∣ (dilatedCoordinate p-1728).val.order-((p:ℤ)-4)
    rw [ord]
    exact ⟨2-(p:ℤ), by ring⟩
  have exps (i : ℕ) : (2:ℤ) ∣ starExponent i := by
    by_cases e : i=1 <;> by_cases d : i=2 <;> simp [starExponent,e,d]
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr (by omega)
  obtain ⟨h, eqn⟩ := Fourier.exact_factor_by_monic_unit (k:=1) (by decide) (pow_one p).symm cop a u
    (dilated_coordinate_tower_roots p).1 (rationalFunction_open_unit p odd _ _)
    (zero_pattern_of_exponents odd _ _ exps) dv lead (yang_leadingCoeff p odd _ _)
  exact ⟨h, congrArg Units.val eqn⟩

/-- Lemma j3unit. The two-term exponent vector gives a rational modular
unit v₃³ and an exact rational function h₃ with j(pz)=v₃³h₃³. -/
theorem cubic_rational_correction (large : 5 ≤ p) :
    ∃ (x y : ℤ) (lattice : YangLattice p (cubicExponents x y)),
      x+y=4 ∧ (p:ℤ) ∣ x+4*y ∧
      let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      let u := rationalFunction p odd (cubicExponents x y) lattice
      ∃ h : Fˣ, dilatedCoordinate p = u.val*h.val^3 := by
  obtain ⟨x, y, t, sum, square, _⟩ := cubic_pair large
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let lattice := cubic_lattice large sum square
  let u := rationalFunction p odd (cubicExponents x y) lattice
  obtain ⟨ord, lead, _, _⟩ := dilatedCoordinate_leading_terms p
  have nz : dilatedCoordinate p ≠ 0 := fun h ↦
    (HahnSeries.leadingCoeff_ne_zero.mp (lead ▸ one_ne_zero)) (congrArg Subtype.val h)
  let a : Fˣ := Units.mk0 _ nz
  have dv : (3:ℤ) ∣ (infinityPlace p).ord (I a.val) - (infinityPlace p).ord (I u.val) := by
    obtain ⟨b, hb⟩ := cubic_infinity_order large odd sum square
    change (infinityPlace p).ord (I u.val) + p = 3*b at hb
    rw [rational_infinity_order]
    change (3:ℤ) ∣ (dilatedCoordinate p).val.order - (infinityPlace p).ord (I u.val)
    rw [ord]
    exact ⟨-b, by omega⟩
  have exps (i : ℕ) : (3:ℤ) ∣ cubicExponents x y i := by
    by_cases e : i=1 <;> by_cases d : i=2 <;> simp [cubicExponents,e,d]
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_three).mpr (by omega)
  obtain ⟨h, eqn⟩ := Fourier.exact_factor_by_monic_unit (k:=1) (by decide) (pow_one p).symm cop a u
    (dilated_coordinate_tower_roots p).2 (rationalFunction_open_unit p odd _ _)
    (zero_pattern_of_exponents odd _ _ exps) dv lead (yang_leadingCoeff p odd _ _)
  exact ⟨x, y, lattice, sum, ⟨t, square⟩, h, congrArg Units.val eqn⟩

end OggCES.J1.Yang
