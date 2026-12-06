/-
SPDX-License-Identifier: Apache-2.0
-/
import OggCES.UpstreamTateBaseChange

/-!
# The image of a Tate-disc center on the rational modular curve

The two projections from the affine base-change square are induced by the
constant inclusion and by the inclusion of rational regular functions. At a
nonzero Tate parameter, this identifies the prime ideal of the image point
on the rational chart directly from germs of rational modular functions.
-/

noncomputable section

namespace OggCES.J0.NormalizedScalarChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PlaneNormalization
open scoped TensorProduct

variable (L : Type) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

/-- The first projection of the scalar-extension square is the map to the constants. -/
theorem affineBaseChange_inv_fst :
    (affineBaseChange L N hN).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap L (regular L N hN))) := by
  change Spec.map _ ≫ (pullbackSpecIso ℚ L (regular ℚ N hN)).inv ≫ pullback.fst _ _ = _
  rw [pullbackSpecIso_inv_fst', ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (normalizationEquiv L N hN).commutes))

/-- The projection to the rational chart is induced by the inclusion of its regular functions. -/
theorem affineBaseChange_inv_snd :
    (affineBaseChange L N hN).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (regularInclusion L N hN)) := by
  change Spec.map _ ≫ (pullbackSpecIso ℚ L (regular ℚ N hN)).inv ≫ pullback.snd _ _ = _
  rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change tensorInclusion L N hN ((1 : L) ⊗ₜ[ℚ] a) = regularInclusion L N hN a
  rw [tensorInclusion_pure, one_smul]

end OggCES.J0.NormalizedScalarChange

namespace OggCES.J0.UpstreamModular

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTate IsDedekindDomain
  ModularCurve NormalizedScalarChange PlaneNormalization

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
  [CompleteSpace L] [NormedAlgebra ℚ_[p] L] [CharZero L] (N : ℕ) [NeZero N]

local notation "hn" => NeZero.ne N
local notation "Fₙ" => laurentBaseChange L (modularFunctionFieldFull N)
local notation "G" => field L N hn

/-- The image of the Tate center under the scheme projection contains exactly
the rational regular functions with positive germ order at that parameter. -/
theorem existsUnique_tate_center_over_rational (β : L) (hβ : β ≠ 0) (hb : ‖β‖ < 1) :
    let e := IntermediateField.equivOfEq (geometric_field L N)
    ∃! w : HeightOneSpectrum (affineRing L N hn),
      (∀ f : Fₙ, DiscCenter.germValuation β (LevelBaseChange.realization p L N hn β hb (e f)) =
        w.valuation G (e f)) ∧
      ∀ a : regular ℚ N hn,
        a ∈ (((NormalizedScalarChange.affineBaseChange L N hn).inv ≫ pullback.snd _ _)
          (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (regular L N hn))).asIdeal ↔
          DiscCenter.germValuation β (LevelBaseChange.realization p L N hn β hb
            (FourierGalois.rationalInclusion L N hn a.val)) < 1 := by
  let e := IntermediateField.equivOfEq (geometric_field L N)
  obtain ⟨w, hw, unique⟩ := unique_center p L N hn β hβ hb
  refine ⟨w, ⟨fun f ↦ DFunLike.congr_fun hw (e f), ?_⟩, ?_⟩
  · intro a
    rw [affineBaseChange_inv_snd]
    let r := regularInclusion L N hn a
    change r ∈ w.asIdeal ↔ DiscCenter.germValuation β
      (LevelBaseChange.realization p L N hn β hb r.val) < 1
    change r ∈ w.asIdeal ↔ ((DiscCenter.germValuation β).comap
      (LevelBaseChange.realization p L N hn β hb).toRingHom) r.val < 1
    rw [hw]
    exact (w.valuation_lt_one_iff_mem (K := G) r).symm
  · intro v hv
    apply unique
    ext f
    obtain ⟨t, rfl⟩ := e.surjective f
    exact hv.1 t

end OggCES.J0.UpstreamModular
