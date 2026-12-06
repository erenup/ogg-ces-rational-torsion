import OggCES.GammaOneYangBoundarySpan
import OggCES.GammaOneYangLatticeLeadingOrder

/-! # The homomorphism from the integral Yang exponent lattice to rational units -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal OggCES.J0 OggCES.J0.IntegralFourier PowerSeries
variable {N : ℕ}

private theorem moment_add (w m n : ℕ → ℤ) : moment N w (m+n) = moment N w m + moment N w n := by
  simp [moment,mul_add,Finset.sum_add_distrib]

private theorem moment_neg (w m : ℕ → ℤ) : moment N w (-m) = -moment N w m := by
  simp [moment]

/-- The integral lattice, using zero outside the finite set of signed representatives. -/
def exponentLattice (N : ℕ) : AddSubgroup (ℕ → ℤ) where
  carrier := {m | YangLattice N m ∧ ∀ i, i ∉ indices N → m i = 0}
  zero_mem' := by simp [YangLattice,total,squareMoment,moment]
  add_mem' := by
    rintro m n ⟨⟨hmt,hms⟩,hm⟩ ⟨⟨hnt,hns⟩,hn⟩
    refine ⟨⟨?_,?_⟩,fun i hi ↦ by simp [hm i hi,hn i hi]⟩
    · rw [total,moment_add]
      exact dvd_add hmt hnt
    · rw [squareMoment,moment_add]
      exact dvd_add hms hns
  neg_mem' := by
    rintro m ⟨⟨ht,hs⟩,hm⟩
    refine ⟨⟨?_,?_⟩,fun i hi ↦ by simp [hm i hi]⟩
    · rw [total,moment_neg]
      exact dvd_neg.mpr ht
    · rw [squareMoment,moment_neg]
      exact dvd_neg.mpr hs

variable [NeZero N]

private theorem leading_add (odd : Odd N) (m n : exponentLattice N) :
    infinityOrder N (m+n).val = infinityOrder N m.val + infinityOrder N n.val := by
  apply mul_left_cancel₀ (show 12*(N:ℤ) ≠ 0 by exact mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr (NeZero.ne N)))
  rw [mul_add,← numerator_sum_eq_order odd _ (m+n).property.1,← numerator_sum_eq_order odd _ m.property.1,
    ← numerator_sum_eq_order odd _ n.property.1]
  exact moment_add (bernoulliNumerator N) _ _

omit [NeZero N] in
private theorem integerUnit_add (m n : ℕ → ℤ) :
    integerUnit N (m+n) = integerUnit N m * integerUnit N n := by
  apply Units.ext
  rw [Units.val_mul,integerUnit_val,integerUnit_val,integerUnit_val]
  have eqn : exponents N (m+n) = exponents N m + exponents N n := by
    simp only [exponents,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  rw [eqn]
  exact EulerRoot.product_add _ _

/-- Addition of signed exponents corresponds to multiplication in the
actual rational function field, including its leading q-power. -/
def rationalUnitHom (odd : Odd N) : exponentLattice N →+ Additive (x1FunctionField N)ˣ :=
  AddMonoidHom.mk' (fun m ↦ Additive.ofMul (rationalFunction N odd m.val m.property.1)) (by
    intro m n
    apply Units.ext
    apply (Fourier.fraction N).injective
    change Fourier.fraction N (rationalFunction N odd (m+n).val (m+n).property.1).val =
      Fourier.fraction N ((rationalFunction N odd m.val m.property.1).val *
        (rationalFunction N odd n.val n.property.1).val)
    rw [map_mul,fraction_rationalFunction,fraction_rationalFunction,fraction_rationalFunction]
    have nz := (map_ne_zero_iff (algebraMap (PowerSeries ℤ) K) (IsFractionRing.injective _ _)).mpr
      (X_ne_zero (R:=ℤ))
    change RationalUnit.integralFraction (infinityOrder N (m+n).val) (integerUnit N (m.val+n.val)) = _
    rw [leading_add odd,integerUnit_add]
    simp only [fourierFraction,RationalUnit.integralFraction,Units.val_mul,map_mul,zpow_add₀ nz]
    ring)

def basisExponent (a : {i : ℕ // i ∈ indices N}) : exponentLattice N :=
  ⟨singlePower N a.val,singlePower_lattice a.property,fun i hi ↦ by
    have ne : i ≠ a.val := fun e ↦ hi (e.symm ▸ a.property)
    exact if_neg ne⟩

theorem rationalUnitHom_basis (odd : Odd N) (a : {i : ℕ // i ∈ indices N}) :
    rationalUnitHom odd (basisExponent a) = Additive.ofMul (basisUnit odd a) := rfl

end OggCES.J1.Yang

