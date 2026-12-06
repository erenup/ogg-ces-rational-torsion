import OggCES.GammaOneYangProductOrders
import OggCES.GammaOneYangResiduePatterns
import OggCES.GammaOneYangModularUnits

/-! # The cubic Yang unit and its orders in the prime-level descent -/

noncomputable section

namespace OggCES.J1.Yang

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation

/-- The exponents of the Yang unit v₃³ in the manuscript. -/
def cubicExponents (x y : ℤ) (i : ℕ) : ℤ :=
  (if i = 1 then -3*x else 0) + (if i = 2 then -3*y else 0)

private theorem cubic_moment {p : ℕ} (large : 5 ≤ p) (x y : ℤ) (w : ℕ → ℤ) :
    moment p w (cubicExponents x y) = w 1*(-3*x) + w 2*(-3*y) := by
  have one : 1 ∈ indices p := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have two : 2 ∈ indices p := Finset.mem_Icc.mpr ⟨by decide,by omega⟩
  simp [moment, cubicExponents, mul_add, mul_ite, Finset.sum_add_distrib, one, two]

/-- There is a two-term exponent vector with total four and square moment
a multiple of p. The multiplier can be taken to be one or two. -/
theorem cubic_pair {p : ℕ} [Fact p.Prime] (large : 5 ≤ p) :
    ∃ x y t : ℤ, x+y=4 ∧ x+4*y=(p : ℤ)*t ∧ (t=1 ∨ t=2) := by
  have nondiv : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with e | e <;> omega
  rcases (by omega : p%3=1 ∨ p%3=2) with one | two
  · let y : ℤ := ((p/3 : ℕ) : ℤ)-1
    refine ⟨4-y, y, 1, by ring, ?_, Or.inl rfl⟩
    have eqn : p = 3*(p/3)+1 := by omega
    have cast : (p : ℤ) = 3*((p/3 : ℕ) : ℤ)+1 := by exact_mod_cast eqn
    dsimp [y]
    omega
  · let y : ℤ := 2*((p/3 : ℕ) : ℤ)
    refine ⟨4-y, y, 2, by ring, ?_, Or.inr rfl⟩
    have eqn : p = 3*(p/3)+2 := by omega
    have cast : (p : ℤ) = 3*((p/3 : ℕ) : ℤ)+2 := by exact_mod_cast eqn
    dsimp [y]
    omega

private theorem cubic_total {p : ℕ} (large : 5 ≤ p) {x y : ℤ} (sum : x+y=4) :
    total p (cubicExponents x y) = -12 := by
  rw [total, cubic_moment large]
  omega

theorem cubic_lattice {p : ℕ} (large : 5 ≤ p) {x y t : ℤ}
    (sum : x+y=4) (square : x+4*y=(p : ℤ)*t) : YangLattice p (cubicExponents x y) := by
  constructor
  · rw [cubic_total large sum]
    decide
  · refine ⟨-3*t, ?_⟩
    rw [squareMoment, cubic_moment large]
    calc
      _ = -3*(x+4*y) := by norm_num; ring
      _ = _ := by rw [square]; ring

/-- At the rational cusp ∞ the order of the cubic unit is congruent to −p
modulo three. This is the order that determines the translation character
of the analytic cube root. -/
theorem cubic_infinity_order {p : ℕ} [NeZero p] (large : 5 ≤ p) (odd : Odd p)
    {x y t : ℤ} (sum : x+y=4) (square : x+4*y=(p : ℤ)*t) :
    (3 : ℤ) ∣ (infinityPlace p).ord (rationalFunctionHom (x1FunctionField p)
      (rationalFunction p odd (cubicExponents x y) (cubic_lattice large sum square)).val) + p := by
  rw [rationalFunction_infinityOrder]
  let m := cubicExponents x y
  have order := numerator_sum_eq_order odd m (cubic_lattice large sum square)
  change moment p (bernoulliNumerator p) (cubicExponents x y) = 12*(p:ℤ)*infinityOrder p m at order
  rw [cubic_moment large] at order
  have eval : bernoulliNumerator p 1*(-3*x) + bernoulliNumerator p 2*(-3*y) =
      (6*(p:ℤ))*(-3*(t-x-2*y)-2*p) := by
    calc
      _ = -18*(x+4*y)+18*(p:ℤ)*(x+2*y)-3*(p:ℤ)^2*(x+y) := by
        norm_num [bernoulliNumerator]; ring
      _ = _ := by rw [square, sum]; ring
  have eqn : (6*(p:ℤ))*(-3*(t-x-2*y)-2*p) = (6*(p:ℤ))*(2*infinityOrder p m) := by
    rw [← eval,order]
    ring
  have pn : (p:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have cancelled := mul_left_cancel₀ (mul_ne_zero (by decide : (6:ℤ)≠0) pn) eqn
  change (3 : ℤ) ∣ infinityOrder p m + p
  omega

/-- The cube of the auxiliary product is a rational modular unit with zero
Euler pattern mod 3. Its order at every nonrational cusp is exactly -1. -/
theorem cubic_unit_orders {p : ℕ} [Fact p.Prime] (large : 5 ≤ p) :
    ∃ (x y : ℤ) (h : YangLattice p (cubicExponents x y)),
      x+y=4 ∧ (p : ℤ) ∣ x+4*y ∧
      let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      let u := rationalFunction p odd (cubicExponents x y) h
      (∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) →
        w.ord (rationalFunctionHom (x1FunctionField p) u.val) = 0) ∧
      (∀ n > 0, Fourier.pattern p 3 (.ofMul u) n = 0) ∧
      ∀ d : (ZMod p)ˣ, (primeCyclotomicCusp p d).ord
        (rationalFunctionHom (x1FunctionField p) u.val) = -1 := by
  obtain ⟨x,y,t,sum,square,_⟩ := cubic_pair large
  let h := cubic_lattice large sum square
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  refine ⟨x,y,h,sum,⟨t,square⟩,rationalFunction_open_unit p odd _ h, ?_, ?_⟩
  · intro n pos
    rw [rationalFunction_pattern_at p 3 odd _ h pos]
    split_ifs with hd
    · rfl
    · let k := representative p n
      have dvd : (3 : ℤ) ∣ cubicExponents x y k := by
        by_cases one : k=1 <;> by_cases two : k=2 <;> simp [cubicExponents,one,two]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd
  · intro d
    have order := yang_cyclotomic_order large odd (cubicExponents x y) h d
    rw [cubic_total large sum] at order
    omega

end OggCES.J1.Yang

