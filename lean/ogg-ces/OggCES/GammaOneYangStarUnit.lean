import OggCES.GammaOneYangDiamond
import OggCES.GammaOneYangModularUnits

/-! # The rational modular unit u⋆ = E₁¹⁶ E₂⁻⁴ and its powered identity -/

noncomputable section
namespace OggCES.J1.Yang

open OggCES.J0 ModularCurve CongruenceSubgroup UpperHalfPlane
open CongruenceFourier ComplexFourier TraceCongruence Filter

/-- Exponents of the modular unit in Lemma ustar(a). -/
def starExponent (i : ℕ) : ℤ := (if i=1 then 16 else 0) + (if i=2 then -4 else 0)

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem star_lattice (large : 5 ≤ N) : YangLattice N starExponent := by
  have one : 1 ∈ indices N := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have two : 2 ∈ indices N := Finset.mem_Icc.mpr ⟨by decide,by omega⟩
  have eval (w : ℕ → ℤ) : moment N w starExponent = w 1*16 + w 2*(-4) := by
    simp [moment,starExponent,mul_add,mul_ite,Finset.sum_add_distrib,one,two]
  constructor
  · change 12 ∣ moment N (fun _ ↦ 1) starExponent
    rw [eval]
    decide
  · change (N:ℤ) ∣ moment N (fun i ↦ (i:ℤ)^2) starExponent
    rw [eval]
    norm_num

private theorem star_value (large : 5 ≤ N) (z : ℍ) :
    product N (NeZero.pos N) starExponent z =
      factor N (NeZero.pos N) 1 z ^ (16:ℕ) / factor N (NeZero.pos N) 2 z ^ (4:ℕ) := by
  have one : 1 ∈ indices N := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have two : 2 ∈ indices N := Finset.mem_Icc.mpr ⟨by decide,by omega⟩
  let u := fun i ↦ factor N (NeZero.pos N) i z
  have split (i : ℕ) (_ : i ∈ indices N) : u i ^ starExponent i =
      (if i=1 then u i ^ (16:ℕ) else 1) * (if i=2 then (u i ^ (4:ℕ))⁻¹ else 1) := by
    by_cases a : i=1
    · subst i; norm_num [starExponent]
    by_cases b : i=2
    · subst i; norm_num [starExponent]
    simp [starExponent,a,b]
  change (∏ i ∈ indices N, u i ^ starExponent i) = u 1 ^ (16:ℕ) / u 2 ^ (4:ℕ)
  rw [Finset.prod_congr rfl split,Finset.prod_mul_distrib]
  simp [one,two,div_eq_mul_inv]

/-- Raising u⋆ to 12N gives an identity between three actual rational
functions, which can be evaluated at any place of the geometric curve. -/
theorem star_power_identity (odd : Odd N) (large : 5 ≤ N) (one : 1 ∈ indices N) (two : 2 ∈ indices N) :
    (rationalFunction N odd starExponent (star_lattice large)).val^(12*N) *
      (rationalFunction N odd (singlePower N 2) (singlePower_lattice two)).val^4 =
      (rationalFunction N odd (singlePower N 1) (singlePower_lattice one)).val^16 := by
  let i := (slashFixed (Gamma1 N)).subtype.comp (Fourier.towerEmbedding N)
  have repr (m : ℕ → ℤ) (h : YangLattice N m) : i (rationalFunction N odd m h).val = (generator N odd m h).value :=
    towerEmbedding_rationalFunction N odd m h
  apply i.injective
  rw [map_mul,map_pow,map_pow,map_pow,repr,repr,repr]
  let z : ℍ := ⟨Complex.I,by simp⟩
  apply (interiorGerm z).injective
  rw [map_mul,map_pow,map_pow,map_pow,interiorGerm_generator,interiorGerm_generator,interiorGerm_generator]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards with q
  change product N _ starExponent (ofComplex q)^(12*N) * product N _ (singlePower N 2) (ofComplex q)^4 =
    product N _ (singlePower N 1) (ofComplex q)^16
  rw [star_value large,singlePower_product two,singlePower_product one,div_pow,
    ← pow_mul,← pow_mul,← pow_mul]
  have nz := factor_ne_zero (NeZero.pos N) (by decide : 0 < 2) (by omega : 2 < N) (ofComplex q)
  rw [Nat.mul_comm 4 (12*N),Nat.mul_comm 16 (12*N),div_mul_cancel₀ _ (pow_ne_zero _ nz),pow_mul]

end OggCES.J1.Yang

