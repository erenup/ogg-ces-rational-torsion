import OggCES.AllLevelEtaTwistCharacter
import OggCES.DyadicTwistedDescent

/-! # Arithmetic and interior orders of eta-twisted functions at every level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function Filter UpperHalfPlane WithZero ModularForm CongruenceFourier CongruenceSubgroup
  CubicCharacter CubicDescent DyadicCohomology IntegralFourier FourierDivisor PadicDisc
open scoped Topology Manifold MatrixGroups

theorem etaTwistGenerator_valuation {N : ℕ} (np : 0<N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d=0) (z : ℍ) : towerValuation z (etaTwistGenerator np c w).value=1 := by
  rw [towerValuation_generator]
  have an : AnalyticAt ℂ (etaTwist N c ∘ ofComplex) (z:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp (etaProduct_holomorphic N _)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have ord : meromorphicOrderAt (etaTwist N c ∘ ofComplex) (z:ℂ) = 0 := by
    rw [an.meromorphicOrderAt_eq,an.analyticOrderAt_eq_zero.mpr (by
      simpa only [comp_apply,ofComplex_apply,etaTwist] using etaProduct_ne_zero N (fun d ↦ 3*c d) z)]
    rfl
  change DiscCenter.expNegOrder (meromorphicOrderAt (etaTwist N c ∘ ofComplex) (z:ℂ))=1
  rw [ord,← WithTop.coe_zero,DiscCenter.expNegOrder_coe,neg_zero,exp_zero]

def etaTwistedFunction {N : ℕ} (np : 0 < N) (f : Functions N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) : tower :=
  fieldEmbedding N f.toMul.val * (etaTwistGenerator np c w).value

theorem etaTwistGenerator_ne_zero {N : ℕ} (np : 0 < N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) : (etaTwistGenerator np c w).value ≠ 0 := by
  intro h
  have val := etaTwistGenerator_valuation np c w (⟨Complex.I, by simp⟩ : UpperHalfPlane)
  exact zero_ne_one (by simpa only [h, map_zero] using val)

theorem etaTwistedFunction_ne_zero {N : ℕ} (np : 0 < N) (f : Functions N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) : etaTwistedFunction np f c w ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr f.toMul.ne_zero) (etaTwistGenerator_ne_zero np c w)

theorem etaTwistedFunction_expansion {N : ℕ} (np : 0<N) (f : Functions N)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d=0) :
    embedAt (w:=8) (by decide) (specialize ℂ (twistedWidthEight f c).val) =
      (fieldEmbedding N f.toMul.val * (etaTwistGenerator np c w).value : tower).val := by
  change embedAt (w:=8) _ (specialize ℂ (substitute 8 _ f.toMul.val.val * twistFraction N c)) = _
  rw [map_mul,map_mul,specialize_substitute_complex (by decide : 0<8)]
  have h : embedAt (w:=8) (by decide) (changeWidth 8 (by decide) (specialize ℂ f.toMul.val.val)) =
      embedAt one_pos (specialize ℂ f.toMul.val.val) := embed_change one_pos (by decide : 0<8) _
  rw [h]
  rfl

/-- The analytic eighth-root character takes values in the dyadic constants. -/
def etaDyadicScalar {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) (g : Gamma0 N) : Mu :=
  ⟨(etaTwistMultiplier c w g).val, 3, (etaTwistMultiplier c w g).property⟩

theorem etaTwistGenerator_slash {N : ℕ} (np : 0 < N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) (g : Gamma0 N) :
    modularSlash g.val (etaTwistGenerator np c w).value =
      (towerMu (etaDyadicScalar c w g)).val * (etaTwistGenerator np c w).value := by
  let a := etaDyadicScalar c w g
  have prim : (a.val : ℂ)^8 = 1 := congrArg Units.val (etaTwistMultiplier c w g).property
  let C : algebraicConstants := ⟨(a.val : ℂ), mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (by decide : 0 < 8) (by rw [prim]; exact isAlgebraic_one))⟩
  have factor : (towerMu a).val = (constantGenerator C).value :=
    Subtype.ext ((towerMu_expansion a).trans (constantGenerator_val C).symm)
  let z : ℍ := ⟨Complex.I, by simp⟩
  rw [factor]
  apply (interiorGerm z).injective
  rw [modularSlash_value, map_mul, interiorGerm_generator, interiorGerm_generator, interiorGerm_generator]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro q
  change ((etaTwistGenerator np c w).slash g.val).f (ofComplex q) =
    ((etaTwistMultiplier c w g : ℂˣ) : ℂ) * etaTwist N c (ofComplex q)
  simp only [TowerGenerator.slash_f, SL_slash_apply, neg_zero, zpow_zero, mul_one]
  exact etaTwist_transform_all c w g (ofComplex q)

theorem etaTwistedFunction_slash {N : ℕ} (np : 0 < N) (f : Functions N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) (g : Gamma0 N) :
    modularSlash g.val (etaTwistedFunction np f c w) =
      (towerMu (etaDyadicScalar c w g)).val * etaTwistedFunction np f c w := by
  have fixed := (rationalFixedEmbedding N f.toMul.val).property g.val g.property
  change modularSlash g.val (fieldEmbedding N f.toMul.val) = fieldEmbedding N f.toMul.val at fixed
  rw [etaTwistedFunction, map_mul, fixed, etaTwistGenerator_slash]
  ac_rfl

theorem etaTwistedFunction_galois {N : ℕ} (np : 0 < N) (f : Functions N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
    towerGalois σ (etaTwistedFunction np f c w) = etaTwistedFunction np f c w := by
  have first := ((gammaZero_rational_fixed np (fieldEmbedding N f.toMul.val)).mpr ⟨f.toMul.val, rfl⟩).2 σ
  have second := etaTwistGenerator_fixed np c w (complexLift σ).toRingEquiv
  apply Subtype.ext
  rw [towerGalois_val]
  change coefficientEquiv _ ((fieldEmbedding N f.toMul.val).val * (etaTwistGenerator np c w).value.val) = _
  rw [map_mul, first, second]
  rfl

end OggCES.J0.DyadicCharacter
