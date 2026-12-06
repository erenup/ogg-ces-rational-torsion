import OggCES.GammaOneScalarExtension
import Mathlib.FieldTheory.LinearDisjoint

/-! # Scalar extension of rational Fourier fields into a second characteristic-zero field -/

noncomputable section

namespace OggCES.J1.Fourier

open ModularCurve OggCES.J0 TensorProduct
open scoped TensorProduct

/-- Over an algebraic extension of the rational constants, a field embedding of a rational
Fourier field extends to its Laurent-series base change in any field containing the constants. -/
theorem exists_baseChange_realization (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (F : IntermediateField ℚ (LaurentSeries ℚ)) {E : Type*} [Field E] [CharZero E] [Algebra K E]
    (i : F →+* E) :
    ∃ φ : laurentBaseChange K F →ₐ[K] E, ∀ x : F,
      φ ⟨coeffEmb K x.val, coeffEmb_mem_laurentBaseChange K x.property⟩ = i x := by
  let : Algebra ℚ F := F.toSubalgebra.algebra
  let T := K ⊗[ℚ] F
  let ev : T →ₐ[K] LaurentSeries K := FourierBaseChange.realize K F.toSubalgebra
  let : IsDomain T := Function.Injective.isDomain ev (FourierBaseChange.realize_injective K F.toSubalgebra)
  let := (Algebra.TensorProduct.isField_of_isAlgebraic ℚ K F (Or.inl inferInstance)).toField
  have pure (x : F) : ev (1 ⊗ₜ[ℚ] x) = coeffEmb K x.val := by
    rw [UpstreamModular.coeffEmb_eq]
    exact (FourierBaseChange.realize_tmul K F.toSubalgebra 1 x).trans (one_smul K _)
  let iso := AlgEquiv.ofInjectiveField ev
  have le : laurentBaseChange K F ≤ ev.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] (⟨f,hf⟩ : F), pure _⟩
  let : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let g : T →ₐ[K] E := AlgHom.liftEquiv ℚ K F E i.toRatAlgHom
  refine ⟨g.comp (iso.symm.toAlgHom.comp (IntermediateField.inclusion le)), fun x ↦ ?_⟩
  let u : laurentBaseChange K F := ⟨coeffEmb K x.val, coeffEmb_mem_laurentBaseChange K x.property⟩
  have eqn : iso.symm (IntermediateField.inclusion le u) = (1 ⊗ₜ[ℚ] x : T) := by
    apply iso.injective
    exact (iso.apply_symm_apply _).trans (Subtype.ext (pure x).symm)
  change g (iso.symm (IntermediateField.inclusion le u)) = i x
  rw [eqn]
  exact (AlgHom.liftEquiv_tmul i.toRatAlgHom (1 : K) x).trans (one_smul K (i x))

end OggCES.J1.Fourier
