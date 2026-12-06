import OggCES.GammaOneHeckeInfinity
import OggCES.GammaOneGeometricHeckeBranches
import OggCES.GammaOneArithmeticFixed
import Mathlib.RingTheory.HahnSeries.Valuation

/-! # Places of the geometric X₁ function field from Fourier expansions at cusps -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier OggCES.J1.GoodHecke
open scoped MatrixGroups

variable (N : ℕ) [NeZero N]
local notation "K" => AlgebraicClosure ℚ
local notation "F" => x1FunctionFieldBar N

/-- The identification of the two algebraic closures used for Fourier coefficients. -/
def fourierConstantEquiv : K ≃ₐ[ℚ] algebraicConstants := by
  let : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsAlgClosure ℚ K := ⟨AlgebraicClosure.isAlgClosed _,AlgebraicClosure.isAlgebraic _⟩
  exact IsAlgClosure.equiv ℚ K algebraicConstants

theorem geometricEmbedding_coefficients (x : F) :
    (geometricEmbedding N x).val.val = algebraicAt one_pos (coeffMap fourierConstantEquiv.toRingHom x.val) := rfl

/-- The image of geometric Fourier expansion is the full Γ₁(N) fixed field. -/
theorem geometricEmbedding_surjective : Function.Surjective (geometricEmbedding N) := by
  intro y
  have mem : y.val.val ∈ scalarImage N := gammaOne_scalar_fixed N ▸ ⟨y.val,y.property,rfl⟩
  obtain ⟨v,hv,e⟩ := mem
  let x := laurentDescent fourierConstantEquiv.symm.toRingHom (x1FunctionField N) ⟨v,hv⟩
  refine ⟨x,Subtype.ext (Subtype.ext ?_)⟩
  rw [geometricEmbedding_coefficients,← e]
  change algebraicAt one_pos (coeffMap _ (coeffMap _ v)) = algebraicAt one_pos v
  rw [coeffMap_coeffMap]
  exact congrArg (algebraicAt one_pos) (HahnSeries.ext (funext fun i ↦ fourierConstantEquiv.apply_symm_apply _))

theorem geometric_fourier_order (x : F) :
    (geometricEmbedding N x).val.val.order = ((infinityPlace N).ord x : ℚ) := by
  rw [geometricEmbedding_coefficients,infinity_order]
  by_cases z : x = 0
  · subst x
    simp
  · have nz : x.val ≠ 0 := fun h ↦ z (Subtype.ext h)
    let i := algebraicConstants.val.toRingHom.comp fourierConstantEquiv.toRingHom
    have eqn : algebraicAt one_pos (coeffMap fourierConstantEquiv.toRingHom x.val) =
        laurentAt one_pos (coeffMap i x.val) := by
      apply congrArg (laurentAt one_pos)
      exact HahnSeries.ext (funext fun _ ↦ rfl)
    rw [eqn,width_one_order _ ((map_ne_zero _).mpr nz),order_coeffMap i.injective]

/-- Slash by the specified matrix, followed by rational-exponent expansion. -/
def cuspExpansion (g : SL(2,ℤ)) : F →+* PuiseuxAmbient :=
  tower.subtype.comp ((modularSlash g).toRingHom.comp ((slashFixed (Gamma1 N)).subtype.comp (geometricEmbedding N)))

theorem cuspExpansion_constant (g : SL(2,ℤ)) (a : K) :
    cuspExpansion N g (algebraMap K F a) = HahnSeries.C ((fourierConstantEquiv a : algebraicConstants) : ℂ) := by
  let c := fourierConstantEquiv a
  have eqn : (geometricEmbedding N (algebraMap K F a)).val = (constantGenerator c).value := by
    apply Subtype.ext
    rw [geometricEmbedding_coefficients,constantGenerator_val]
    change algebraicAt one_pos (coeffMap fourierConstantEquiv.toRingHom (algebraMap K (LaurentSeries K) a)) = _
    rw [coeffMap_algebraMap_apply,LaurentSeries.algebraMap_apply,algebraicAt_C]
    rfl
  change (modularSlash g (geometricEmbedding N _).val).val = _
  rw [eqn,constant_mem_levelOne c g trivial,constantGenerator_val]

theorem cuspExpansion_j (g : SL(2,ℤ)) : cuspExpansion N g (geometricJ N) = jValue.val := by
  change (modularSlash g (geometricEmbedding N _).val).val = _
  rw [← rationalCoordinate_geometric,geometricEmbedding_rational,towerEmbedding_rationalCoordinate]
  exact congrArg Subtype.val ((dilatedJ_fixed_iff one_pos g).mpr (Gamma0_mem.mpr (Subsingleton.elim _ _)))

/-- The valuation subring of Hahn series with nonnegative leading exponent. -/
def regularPuiseux : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

theorem regular_iff (x : PuiseuxAmbient) : x ∈ regularPuiseux ↔ 0 ≤ x.order := by
  exact HahnSeries.zero_le_orderTop_iff

private def expansionRing (g : SL(2,ℤ)) : ValuationSubring F :=
  regularPuiseux.comap (cuspExpansion N g)

private theorem expansionRing_exists (g : SL(2,ℤ)) :
    ∃ v : GeometricPlace N, v.toValuationSubring = expansionRing N g := by
  let := finite_over_geometricJ N
  apply Place.exists_of_valuationSubring_of_finiteDimensional (geometricJ N)
  · intro a
    change cuspExpansion N g (algebraMap K F a) ∈ regularPuiseux
    rw [regular_iff,cuspExpansion_constant,HahnSeries.order_C]
  · intro h
    have mem : geometricJ N ∈ expansionRing N g := h ▸ trivial
    change cuspExpansion N g (geometricJ N) ∈ regularPuiseux at mem
    rw [regular_iff,cuspExpansion_j,← towerEmbedding_rationalCoordinate N,← geometricEmbedding_rational,
      rationalCoordinate_geometric,geometric_fourier_order,infinity_order_j] at mem
    norm_num at mem

/-- The place of the actual geometric curve defined by the expansion at g∞. -/
def fourierCuspPlace (g : SL(2,ℤ)) : GeometricPlace N := (expansionRing_exists N g).choose

theorem mem_fourierCuspPlace (g : SL(2,ℤ)) (x : F) :
    x ∈ (fourierCuspPlace N g).toValuationSubring ↔ 0 ≤ (cuspExpansion N g x).order := by
  rw [show (fourierCuspPlace N g).toValuationSubring = expansionRing N g from (expansionRing_exists N g).choose_spec]
  exact regular_iff _

theorem fourierCuspPlace_one : fourierCuspPlace N 1 = infinityPlace N := by
  apply Place.ext
  ext x
  rw [mem_fourierCuspPlace]
  change 0 ≤ (modularSlash 1 (geometricEmbedding N x).val).val.order ↔ _
  rw [modularSlash_one,geometric_fourier_order,infinity_order]
  change 0 ≤ ((x.val.order : ℤ) : ℚ) ↔ 0 ≤ x.val.order
  exact_mod_cast Iff.rfl

theorem fourierCuspPlace_pole (g : SL(2,ℤ)) : (fourierCuspPlace N g).ord (geometricJ N) < 0 := by
  by_contra! bound
  have mem := (mem_fourierCuspPlace N g _).mp
    ((fourierCuspPlace N g).mem_toValuationSubring_of_ord_nonneg_alt (geometricJ_ne_zero N) bound)
  rw [cuspExpansion_j,← towerEmbedding_rationalCoordinate N,← geometricEmbedding_rational,
    rationalCoordinate_geometric,geometric_fourier_order,infinity_order_j] at mem
  norm_num at mem

end OggCES.J1.Cuspidal

