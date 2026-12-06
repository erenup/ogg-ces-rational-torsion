import OggCES.DyadicModularLineCover
import OggCES.SectionKummerRadicand

/-! # The finite étale normalization from the evaluated sections on the modular curve -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicCurve.SemistableModel OggCES.DyadicCover OggCES.DyadicPicard
open scoped MonoidalCategory
namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP
variable (N : ℕ) [NeZero N]
local notation "Xint" => ModularCurve.IgusaScheme N 2
local notation "P" => modFourProjection N
local notation "G" => primeToFour N
local instance : IsIntegral Xint := isIntegral N 2

/-- The local square charts imply finiteness and étaleness on the localized model. -/
theorem finite_etale_of_local_square_charts {g : (Xint).functionField} (charts : HasLocalSquareCharts g) :
    IsFinite (genericMap g).fromNormalization ∧ Etale (genericMap g).fromNormalization := by
  choose W hx hW using charts
  apply finite_etale_dyadic_normalization N g W _ hW
  exact top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hx x⟩)

set_option backward.isDefEq.respectTransparency.types false in
/-- The same true sections of the integral line provide a square chart
about every point for one scalar twist of their radicand. -/
theorem exists_sectionRadicand_with_charts (odd : ¬ 2 ∣ N) (L : (Xint).Modules)
    (line : Scheme.Modules.IsInvertible L) (pairing : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (special : Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _)) :
    ∃ (d : SectionRadicand L) (c : (baseRing 2)ˣ),
      let g := baseToFunctionField (igusaTo N 2) (c⁻¹).val * d.radicand.val
      HasLocalSquareCharts g := by
  have proper : IsProper (igusaTo N 2) := (isProper_and_smooth_and_geometricallyIntegral N 2 odd).1
  have : CompactSpace Xint := QuasiCompact.compactSpace_of_compactSpace (igusaTo N 2)
  obtain ⟨d⟩ := exists_sectionRadicand L line pairing
  let δ := (Scheme.Modules.pullbackCongr (primeToFour_projection N)).app L ≪≫ special.some
  obtain ⟨four,onto,ker⟩ := modFour_affine_cover_reduction N odd d.cover
  obtain ⟨a,ha⟩ := d.modFour_unit P G δ four onto ker
  obtain ⟨c,hc⟩ := exists_scalar_of_mod_four_unit N odd d.cover d.coefficient a ha
  exact ⟨d,c,local_charts_of_mod_four_square_lifts N d.cover d.coefficient d.radicand d.meromorphic c hc⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The normalization uses the value of the pairing on an actual local
section of L. This retains the section needed to compute its half-divisor. -/
theorem exists_etale_sectionRadicand (odd : ¬ 2 ∣ N) (L : (Xint).Modules)
    (line : Scheme.Modules.IsInvertible L) (pairing : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (special : Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _)) :
    ∃ (d : SectionRadicand L) (c : (baseRing 2)ˣ),
      let g := baseToFunctionField (igusaTo N 2) (c⁻¹).val * d.radicand.val
      IsFinite (genericMap g).fromNormalization ∧ Etale (genericMap g).fromNormalization := by
  obtain ⟨d,c,charts⟩ := exists_sectionRadicand_with_charts N odd L line pairing special
  exact ⟨d,c,finite_etale_of_local_square_charts N charts⟩

end ModularCurve.IgusaScheme
