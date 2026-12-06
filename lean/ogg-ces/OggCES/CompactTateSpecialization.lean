/-
SPDX-License-Identifier: Apache-2.0
-/
import OggCES.GluedModelBaseChange
import OggCES.NormalizedTateProjection

/-! Tate-disc centers as points of the base change of the compact modular curve. -/

noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTate PlaneNormalization NormalizedCharts FourierGalois IsDedekindDomain ModularCurve
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (L : Type) [Field L] [CharZero L] (N : ℕ) (hn : N ≠ 0)

/-- The finite j-chart in the scheme-theoretic base change of the compact rational model. -/
def tateChartInFiber : Spec (.of (affineRing L N hn)) ⟶
    pullback (modelToConstants ℚ N hn) (constantProjection ℚ L) :=
  affineOpen L N hn ≫ (modelBaseChange L N hn).hom

private theorem regular_chart_projection :
    affineOpen L N hn ≫ modelToRational L N hn =
      Spec.map (CommRingCat.ofHom (regularInclusion L N hn)) ≫ affineOpen ℚ N hn := by
  change (_ ≫ colimit.ι _ WalkingSpan.left) ≫ colimMap (changeDiagram L N hn) =
    _ ≫ _ ≫ colimit.ι _ WalkingSpan.left
  erw [Category.assoc, ι_colimMap, ← Category.assoc, ← Category.assoc]
  congr 1
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  erw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change chartMap L N hn (firstChart ℚ N hn) ((1 : L) ⊗ₜ[ℚ] (x : firstChart ℚ N hn)) = _
  rw [chartMap_pure, map_one, one_mul]
  rfl

/-- Projection to the rational compact curve contracts the affine prime along the
inclusion of rational regular functions and then embeds it in the rational chart. -/
theorem tateChartInFiber_fst :
    tateChartInFiber L N hn ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (regularInclusion L N hn)) ≫ affineOpen ℚ N hn := by
  unfold tateChartInFiber modelBaseChange
  erw [Category.assoc, IsPullback.isoPullback_hom_fst]
  exact regular_chart_projection L N hn

section Disc

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable (p : ℕ) [Fact p.Prime] (W : Type) [NontriviallyNormedField W]
  [CompleteSpace W] [NormedAlgebra ℚ_[p] W] [CharZero W] (n : ℕ) [NeZero n]
local notation "hn" => NeZero.ne n
local notation "Fₙ" => laurentBaseChange W (modularFunctionFieldFull n)

/-- Each nonzero parameter in the open p-adic disc determines a unique point in the
compact base change represented by a height-one prime that computes all FLT function germs. -/
theorem existsUnique_compact_tate_center (β : W) (hβ : β ≠ 0) (hb : ‖β‖ < 1) :
    let e := IntermediateField.equivOfEq (geometric_field W n)
    ∃! x : ↑(pullback (modelToConstants ℚ n hn) (constantProjection ℚ W)),
      ∃ w : HeightOneSpectrum (affineRing W n hn),
        x = tateChartInFiber W n hn (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (regular W n hn)) ∧
        (∀ f : Fₙ, DiscCenter.germValuation β (LevelBaseChange.realization p W n hn β hb (e f)) =
          w.valuation (field W n hn) (e f)) ∧
        ∀ a : regular ℚ n hn, a ∈ (((NormalizedScalarChange.affineBaseChange W n hn).inv ≫
          pullback.snd _ _) (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (regular W n hn))).asIdeal ↔
          DiscCenter.germValuation β (LevelBaseChange.realization p W n hn β hb
            (rationalInclusion W n hn a.val)) < 1 := by
  let point (w : HeightOneSpectrum (affineRing W n hn)) :=
    tateChartInFiber W n hn (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (regular W n hn))
  obtain ⟨w, hw, unique⟩ := existsUnique_tate_center_over_rational p W n β hβ hb
  refine ⟨point w, ⟨w, rfl, hw⟩, ?_⟩
  rintro x ⟨v, rfl, hv⟩
  exact congrArg point (unique v hv)

end Disc
end OggCES.J0.UpstreamModular
