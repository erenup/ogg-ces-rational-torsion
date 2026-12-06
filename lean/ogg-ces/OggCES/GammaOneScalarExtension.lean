import OggCES.GammaOneTowerField
import OggCES.GammaZeroArithmeticField
import OggCES.UpstreamModularFunctionField
import Theorems.Thm_ModularCurve_jqModC_mem_intFormRatiosC

/-! # The arithmetic X₁(N) field after extending the constants -/

noncomputable section
namespace OggCES.J1.Fourier

open OggCES.J0 ModularCurve CongruenceSubgroup CongruenceFourier
open scoped MatrixGroups

/-- Scalar extension of the upstream arithmetic function field, in the original parameter. -/
abbrev scalarField (N : ℕ) := laurentBaseChange algebraicConstants (x1FunctionField N)

def scalarImage (N : ℕ) : Subfield PuiseuxAmbient :=
  (scalarField N).toSubfield.map (algebraicAt one_pos)

abbrev jLine := IntermediateField.adjoin algebraicConstants {jqModC algebraicConstants}

theorem algebraicAt_coeffEmb (q : LaurentSeries ℚ) :
    algebraicAt one_pos (coeffEmb algebraicConstants q) = ambientMap q := by
  change laurentAt one_pos (LaurentEquation.change algebraicConstants.val.toRingHom
    (coeffEmb algebraicConstants q)) = laurentAt one_pos (FourierBaseChange.coefficients ℂ q)
  apply congrArg
  rw [UpstreamModular.coeffEmb_eq]
  apply HahnSeries.ext
  funext i
  exact map_ratCast algebraicConstants.val.toRingHom (q.coeff i)

theorem j_mem_scalarField (N : ℕ) : jqModC algebraicConstants ∈ scalarField N := by
  have mem : jqModC ℚ ∈ x1FunctionField N :=
    intFormRatiosC_subset ℚ _ (jqModC_mem_intFormRatiosC ℚ (Gamma1 N))
  have eqn : coeffEmb algebraicConstants (jqModC ℚ) = jqModC algebraicConstants :=
    map_jqModC (algebraMap ℚ algebraicConstants)
  exact eqn ▸ coeffEmb_mem_laurentBaseChange algebraicConstants mem

theorem jLine_le_scalarField (N : ℕ) : jLine ≤ scalarField N :=
  IntermediateField.adjoin_simple_le_iff.mpr (j_mem_scalarField N)

theorem jLine_image : jLine.toSubfield.map (algebraicAt one_pos) = algebraicJField := by
  have constImage : algebraicAt one_pos '' Set.range (algebraMap algebraicConstants (LaurentSeries algebraicConstants)) =
      Set.range (fun c : algebraicConstants ↦ (HahnSeries.C (c:ℂ) : PuiseuxAmbient)) := by
    have hc : algebraMap algebraicConstants (LaurentSeries algebraicConstants) = HahnSeries.C :=
      RingHom.ext (LaurentSeries.algebraMap_apply algebraicConstants)
    rw [hc]
    ext x
    constructor
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩
      exact ⟨c,(algebraicAt_C one_pos c).symm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨_,⟨c,rfl⟩,algebraicAt_C one_pos c⟩
  rw [jLine, IntermediateField.adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    constImage, Set.image_singleton, UpstreamModular.j_eq, algebraicAt_coordinate, algebraicJField]

theorem scalarImage_le_slashFixed (N : ℕ) [NeZero N] :
    scalarImage N ≤ (slashFixed (Gamma1 N)).map tower.subtype := by
  apply Subfield.map_le_iff_le_comap.mpr
  apply IntermediateField.adjoin_le_subfield
  · rintro _ ⟨c,rfl⟩
    refine ⟨(constantGenerator c).value, fun g _ ↦ constant_mem_levelOne c g (Subgroup.mem_top _), ?_⟩
    change (constantGenerator c).value.val = algebraicAt one_pos (algebraMap _ _ c)
    rw [constantGenerator_val, LaurentSeries.algebraMap_apply, algebraicAt_C]
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨v,hv,eqn⟩ := arithmetic_field_mem_slashFixed N hq
    exact ⟨v,hv,eqn.trans (algebraicAt_coeffEmb q).symm⟩

end OggCES.J1.Fourier

