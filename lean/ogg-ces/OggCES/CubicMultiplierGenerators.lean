import OggCES.CubicMultiplierExpansions
import OggCES.CubicMultiplierCusps
import OggCES.CubicTowerScalars

/-! # The two cubic multipliers inside the full congruence tower -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open CongruenceFourier IntegralFourier TraceCongruence UpperHalfPlane PowerSeries Filter
open scoped MatrixGroups Topology

private def poleFraction (A : PowerSeries ℤ) : K :=
  (algebraMap _ K (X : PowerSeries ℤ))^(-1:ℤ) * algebraMap _ K A

private theorem pole_spec (A : PowerSeries ℤ) :
    specialize ℂ (poleFraction A) = laurent (-1) 1 (map (Int.castRingHom ℂ) A) := by
  simp [poleFraction, laurent]

def WidthThreeExpansion.generator {F : ℍ → ℂ} (E : WidthThreeExpansion F)
    (modular : IsCongruenceMeromorphicFunction F) : TowerGenerator where
  width := 3
  f := F
  modular := modular
  fourier := specialize ℂ (poleFraction E.series)
  represents := by
    refine ⟨fun q ↦ q^(-1:ℤ)*E.regular q,E.regular,-1,1,E.values,E.analytic,E.at_zero,
      .of_forall (fun q ↦ by simp),fun i ↦ ?_,?_⟩
    · rw [one_mul,E.taylor,coeff_map]
      exact (isIntegral_intCast _).isAlgebraic
    · rw [pole_spec,E.taylor]

theorem WidthThreeExpansion.fixed_coefficients {F : ℍ → ℂ} (E : WidthThreeExpansion F)
    (m : IsCongruenceMeromorphicFunction F) (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ (E.generator m).value.val = (E.generator m).value.val := by
  let k := poleFraction E.series
  have eqn : (E.generator m).value.val = laurentAt (w:=3) (by decide) (JFourier.asLaurent ℂ k) :=
    (laurentAt_classical _ _).symm
  rw [eqn,laurentAt_galois,← FourierBaseChange.coefficients_asLaurent ℂ,FourierGalois.act_rational]

theorem WidthThreeExpansion.generator_ne_zero {F : ℍ → ℂ} (E : WidthThreeExpansion F)
    (m : IsCongruenceMeromorphicFunction F) : (E.generator m).value ≠ 0 := by
  have nonzero : E.series ≠ 0 := by
    intro zero
    have h := congrArg (coeff 0) E.taylor
    simp [taylorAtZero,zero,E.at_zero] at h
  have injective := IsFractionRing.injective (PowerSeries ℤ) K
  have nx : algebraMap _ K (X : PowerSeries ℤ) ≠ 0 := by
    intro e
    exact X_ne_zero (injective (e.trans (map_zero _).symm))
  have na : algebraMap _ K E.series ≠ 0 := fun e ↦ nonzero (injective (e.trans (map_zero _).symm))
  have nk : poleFraction E.series ≠ 0 := mul_ne_zero (zpow_ne_zero _ nx) na
  have eqn : (E.generator m).value.val = embedAt (w:=3) (by decide) (specialize ℂ (poleFraction E.series)) := rfl
  intro zero
  have h := congrArg Subtype.val zero
  rw [eqn] at h
  exact (map_ne_zero _).mpr ((map_ne_zero _).mpr nk) h

def gammaGenerator := gammaTwo_expansion.generator gammaTwo_modular

def etaGenerator := etaQuotient_expansion.generator etaQuotient_modular

theorem gammaGenerator_ne_zero : gammaGenerator.value ≠ 0 := gammaTwo_expansion.generator_ne_zero _
theorem etaGenerator_ne_zero : etaGenerator.value ≠ 0 := etaQuotient_expansion.generator_ne_zero _

/-- A scalar functional equation for a generator gives the same equation
for its value under the actual right slash on the arithmetic tower. -/
theorem generator_eigenvalue (i : TowerGenerator) (g : SL(2,ℤ)) (u : MuThree)
    (law : ∀ z : ℍ, i.f (g • z) = (u.val : ℂ) * i.f z) :
    modularSlash g i.value = towerScalar u * i.value := by
  let s : Fin 3 → TowerGenerator := ![i.slash g, scalarGenerator u, i]
  let P : MvPolynomial (Fin 3) ℤ := .X 0 - .X 1 * .X 2
  have at_point (z : ℍ) : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (s k).f z) P = 0 := by
    simpa [s,P,TowerGenerator.slash_f,ModularForm.SL_slash_apply] using sub_eq_zero.mpr (law z)
  have rel := (TowerGenerator.relation_order_iff s P).mpr (fun z ↦ by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact .of_forall fun w ↦ at_point (ofComplex w))
  rw [modularSlash_value]
  change (i.slash g).value = (scalarGenerator u).value * i.value
  simpa [s,P,sub_eq_zero] using rel

theorem gammaGenerator_slash (g : SL(2,ℤ)) :
    modularSlash g gammaGenerator.value = towerScalar (thetaTwo g) * gammaGenerator.value :=
  generator_eigenvalue gammaGenerator g _ (gammaTwo_transform g)

theorem etaGenerator_slash (g : CongruenceSubgroup.Gamma0 3) :
    modularSlash g.val etaGenerator.value = towerScalar (thetaB g) * etaGenerator.value :=
  generator_eigenvalue etaGenerator g.val _ (etaQuotient_transform g)

/-- The cube of the chosen tower root is the modular invariant j itself. -/
theorem gammaGenerator_cube : gammaGenerator.value^3 = jValue := by
  let j := dilatedJGenerator 1 one_pos
  let s : Fin 2 → TowerGenerator := ![gammaGenerator,j]
  let P : MvPolynomial (Fin 2) ℤ := (.X 0)^3 - .X 1
  have at_point (z : ℍ) : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (s k).f z) P = 0 := by
    have dz : dilatePoint 1 one_pos z = z := by ext; simp [dilatePoint]
    simpa [s,P,gammaGenerator,WidthThreeExpansion.generator,j,dilatedJGenerator,dz] using
      sub_eq_zero.mpr (gammaTwo_cube z)
  have rel := (TowerGenerator.relation_order_iff s P).mpr (fun z ↦ by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact .of_forall fun w ↦ at_point (ofComplex w))
  simpa [s,P,j,jValue,sub_eq_zero] using rel

end OggCES.J0.CubicCharacter
