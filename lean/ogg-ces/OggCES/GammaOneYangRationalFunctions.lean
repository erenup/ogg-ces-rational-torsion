import OggCES.GammaOneYangCuspParameters
import OggCES.GammaOneYangFourierProduct
import OggCES.GammaOneArithmeticFixed
import OggCES.ActualIntegralUnitComparison

/-! # Yang products in the rational function field of the actual modular curve X₁(N) -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J0 OggCES.J1 ModularCurve UpperHalfPlane Function Filter CongruenceSubgroup
  TraceCongruence CongruenceFourier ComplexFourier IntegralFourier PowerSeries ModularForm
open scoped MatrixGroups Topology

private theorem product_cusps (N : ℕ) [NeZero N] (m : ℕ → ℤ) :
    AtAllCusps (product N (NeZero.pos N) m) := by
  classical
  have aux (S : Finset ℕ) : AtAllCusps (fun z ↦ ∏ g ∈ S, factor N (NeZero.pos N) g z ^ m g) := by
    induction S using Finset.induction_on with
    | empty =>
      intro γ
      exact ⟨1,one_pos,fun _ ↦ 1,MeromorphicAt.const 1 0,fun _ ↦ by simp⟩
    | insert g S absent ih =>
      intro γ
      obtain ⟨w,wp,wr⟩ := factor_at_all_cusps N g γ
      obtain ⟨v,vp,vr⟩ := ih γ
      have pos := Nat.mul_pos wp vp
      obtain ⟨W,hW,Wrep⟩ := wr.of_dvd pos (dvd_mul_right w v)
      obtain ⟨V,hV,Vrep⟩ := vr.of_dvd pos (dvd_mul_left v w)
      refine ⟨w*v,pos,fun q ↦ W q ^ m g * V q,(hW.zpow _).mul hV,fun z ↦ ?_⟩
      simp only [Finset.prod_insert absent]
      exact congrArg₂ (·*·) (congrArg (fun t : ℂ ↦ t^(m g)) (Wrep z)) (Vrep z)
  exact aux (indices N)

theorem product_modular (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (lattice : YangLattice N m) :
    IsCongruenceMeromorphicFunction (product N (NeZero.pos N) m) := by
  refine ⟨⟨N,NeZero.pos N,fun γ hγ ↦ funext fun z ↦ ?_⟩,fun z ↦ ?_,fun γ ↦ ?_⟩
  · have mem : γ ∈ Gamma1 N := by
      simp only [Gamma1_mem,Gamma_mem] at *
      exact ⟨hγ.1,hγ.2.2.2,hγ.2.2.1⟩
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using product_gammaOne N odd m lattice γ mem z
  · exact ((product_differentiableOn N (NeZero.pos N) m).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt
  · simpa only [SL_slash_def,neg_zero,zpow_zero,mul_one] using product_cusps N m γ

/-- Integral unit series in the computed Laurent fraction. -/
def integerUnit (N : ℕ) (m : ℕ → ℤ) : (PowerSeries ℤ)ˣ :=
  (show IsUnit (EulerRoot.product (exponents N m)) from
    isUnit_iff_constantCoeff.mpr (by simp)).unit

@[simp] theorem integerUnit_val (N : ℕ) (m : ℕ → ℤ) :
    (integerUnit N m).val = EulerRoot.product (exponents N m) := IsUnit.unit_spec _

def fourierFraction (N : ℕ) (m : ℕ → ℤ) : K :=
  RationalUnit.integralFraction (infinityOrder N m) (integerUnit N m)

theorem fourierFraction_ne_zero (N : ℕ) (m : ℕ → ℤ) : fourierFraction N m ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℤ) K)).mpr X_ne_zero))
    ((map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℤ) K)).mpr (integerUnit N m).ne_zero)

/-- An actual generator of the congruence tower with the given signed product as its function. -/
def generator (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) : TowerGenerator where
  width := 1
  f := product N (NeZero.pos N) m
  modular := product_modular N odd m h
  fourier := specialize ℂ (fourierFraction N m)
  represents := by
    change Represents 1 _ _
    simpa only [fourierFraction,RationalUnit.specialized,integerUnit_val] using product_represents (NeZero.pos N) odd m h

theorem generator_laurent (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) :
    (generator N odd m h).value.val = laurentAt one_pos (JFourier.asLaurent ℂ (fourierFraction N m)) :=
  (laurentAt_classical one_pos _).symm

/-- The unpowered product descends with its exact width-one coordinate to ℚ(X₁(N)). -/
theorem mem_x1FunctionField (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) :
    JFourier.asLaurent ℚ (fourierFraction N m) ∈ x1FunctionField N := by
  let i := generator N odd m h
  have val := generator_laurent N odd m h
  have fixed : i.value ∈ slashFixed (Gamma1 N) := by
    intro γ hγ
    rw [modularSlash_value]
    apply TowerGenerator.value_eq_of_function_eq
    funext z
    rw [TowerGenerator.slash_f,SL_slash_apply,neg_zero,zpow_zero,mul_one]
    exact product_gammaOne N odd m h γ hγ z
  have arith (σ) : towerGalois σ i.value = i.value := by
    apply Subtype.ext
    change coefficientEquiv _ (generator N odd m h).value.val = _
    rw [val,laurentAt_galois,← FourierBaseChange.coefficients_asLaurent,FourierGalois.act_rational]
  obtain ⟨x,hx⟩ := (Fourier.gammaOne_rational_fixed N i.value).mp ⟨fixed,arith⟩
  have equality := (congrArg Subtype.val hx).trans val
  rw [Fourier.towerEmbedding_val,← FourierBaseChange.coefficients_asLaurent] at equality
  exact ((FourierBaseChange.coefficients ℂ).injective ((laurentAt one_pos).injective equality)) ▸ x.property

/-- The signed product, as a nonzero element of the rational Γ₁ function field. -/
def rationalFunction (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) :
    (x1FunctionField N)ˣ := Units.mk0 ⟨_,mem_x1FunctionField N odd m h⟩ (by
  intro zero
  have eqn := congrArg Subtype.val zero
  exact (map_ne_zero _).mpr (fourierFraction_ne_zero N m) eqn)

theorem towerEmbedding_rationalFunction (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) :
    (Fourier.towerEmbedding N (rationalFunction N odd m h).val).val = (generator N odd m h).value := by
  apply Subtype.ext
  rw [Fourier.towerEmbedding_val,generator_laurent]
  change laurentAt one_pos (FourierBaseChange.coefficients ℂ (JFourier.asLaurent ℚ _)) = _
  rw [FourierBaseChange.coefficients_asLaurent]

/-- The actual rational function has the prescribed Fourier fraction. -/
theorem fraction_rationalFunction (N : ℕ) [NeZero N] (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) :
    Fourier.fraction N (rationalFunction N odd m h).val = fourierFraction N m :=
  (JFourier.asLaurent ℚ).injective (Fourier.fraction_spec N _)

theorem rationalFunction_pattern (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (odd : Odd N)
    (m : ℕ → ℤ) (h : YangLattice N m) (k : ℕ) :
    Fourier.pattern N ℓ (.ofMul (rationalFunction N odd m h)) (k+1) = (exponents N m k : ZMod ℓ) := by
  let f := rationalFunction N odd m h
  let t := (padic ℓ) ((Units.map (Fourier.fraction N).toMonoidHom).toAdditive (Additive.ofMul f))
  have unit : (Weierstrass.unitPart t.toMul).val = (integerUnit N m).val.map (Int.castRingHom ℤ_[ℓ]) := by
    apply Weierstrass.unitPart_of_laurent (infinityOrder N m) (integerUnit N m) (by simp)
    refine ⟨1,1,one_ne_zero,one_ne_zero,?_⟩
    rw [div_self',one_mul]
    apply Units.ext
    change specialize ℤ_[ℓ] (Fourier.fraction N f.val) = _
    rw [fraction_rationalFunction]
    simp [fourierFraction,RationalUnit.integralFraction,Weierstrass.parameter,Weierstrass.seriesUnit]
  change EulerRoot.pattern ℓ (Weierstrass.unitPart t.toMul).val (k+1) = _
  rw [unit,integerUnit_val,product_pattern_succ]

end OggCES.J1.Yang
