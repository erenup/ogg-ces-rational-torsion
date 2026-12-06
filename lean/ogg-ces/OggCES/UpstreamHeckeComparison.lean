import OggCES.UpstreamDivisorComparison
import OggCES.UpstreamFLT.Def_AlgebraicCurve_PlaceCorrespondence
import OggCES.CompactFieldPullback

/-! Pullback of divisors along a finite embedding of level fields, and the
residue-degree weights for pushforward. -/

section
noncomputable section

namespace OggCES.J0.UpstreamModular
open AlgebraicCurve AlgebraicGeometry CompactChart CompactWeil NormalizedCharts GlobalTate
  IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
set_option maxHeartbeats 300000
attribute [local irreducible] JFourier.generatedField
set_option synthInstance.maxHeartbeats 1500

variable {M N : ℕ} (hm : M ≠ 0) (hn : N ≠ 0)
local notation "Lₘ" => field ℚ M hm
local notation "Lₙ" => field ℚ N hn

local instance (priority := 999999) pullAlgebra (a : ℕ) (ha : a ≠ 0) : Algebra ℚ (field ℚ a ha) :=
  (field ℚ a ha).toSubalgebra.algebra
local instance pullField (a : ℕ) (ha : a ≠ 0) : Field (field ℚ a ha) := (field ℚ a ha).toField
theorem finiteForPull {K L : Type} [Field K] [Field L] {i : K →+* L} (h : i.Finite) :
    letI := i.toAlgebra; FiniteDimensional K L := h
theorem restrict_place (i : Lₘ →ₐ[ℚ] Lₙ) (f : i.toRingHom.Finite)
    (φ : Lₘ →ₐ[ℚ] Lₙ) (hφ : φ.toRingHom.IsIntegral)
    (commute : ∀ x : Lₘ, i x = φ x)
    (w : Place ℚ Lₙ) :
    CompactFieldPullback.image hm hn i.toRingHom (finiteForPull f) (center (k := ℚ) hn w) =
      center (k := ℚ) hm (Place.restrictAlong (K := ℚ) (F := Lₘ) (F' := Lₙ) φ hφ w) ∧
    CompactFieldPullback.index hm hn i.toRingHom (finiteForPull f) (center (k := ℚ) hn w) =
      Place.ramificationIndexAlong (K := ℚ) (F := Lₘ) (F' := Lₙ) φ w := by
  have positive : 0 < Place.ramificationIndexAlong (K := ℚ) (F := Lₘ) (F' := Lₙ) φ w := by
    let := algebraAlong φ
    have := isScalarTower_along φ
    have := isIntegral_along φ hφ
    exact w.ramificationIndex_pos (F := Lₘ)
  apply CompactFieldPullback.unique_image_index hm hn i.toRingHom (finiteForPull f) _ _ _ (by exact_mod_cast positive)
  intro u
  calc
    _ = w.ord (i u.val) := (center_order hn w (Units.map i.toRingHom.toMonoidHom u)).symm
    _ = w.ord (φ u.val) := congrArg w.ord (commute u.val)
    _ = _ := (w.ord_restrictAlong φ hφ u.val).trans
      (congrArg (fun t : ℤ ↦ (Place.ramificationIndexAlong (K := ℚ) (F := Lₘ) (F' := Lₙ) φ w : ℤ) * t)
        (center_order hm (Place.restrictAlong (K := ℚ) (F := Lₘ) (F' := Lₙ) φ hφ w) u))

theorem pull_comparison (i : Lₘ →ₐ[ℚ] Lₙ) (f : i.toRingHom.Finite)
    (φ : Lₘ →ₐ[ℚ] Lₙ) (hφ : φ.toRingHom.IsIntegral)
    (commute : ∀ x : Lₘ, i x = φ x)
    [HasPrincipalDivisors ℚ Lₙ] (d : Divisor ℚ Lₘ) :
    divisorEquiv (k := ℚ) hn (Divisor.pullbackAlong (K := ℚ) (F := Lₘ) (F' := Lₙ) φ hφ d) =
      CompactFieldPullback.pull hm hn i.toRingHom (finiteForPull f) (divisorEquiv (k := ℚ) hm d) := by
  ext x
  obtain ⟨w,rfl⟩ := center_surjective hn x
  rw [divisorEquiv_apply_center, Divisor.pullbackAlong_apply]
  change _ = CompactFieldPullback.index hm hn i.toRingHom (finiteForPull f) (center (k := ℚ) hn w) *
    divisorEquiv (k := ℚ) hm d (CompactFieldPullback.image hm hn i.toRingHom (finiteForPull f) (center (k := ℚ) hn w))
  obtain ⟨p,e⟩ := restrict_place hm hn i f φ hφ commute w
  rw [p,e,divisorEquiv_apply_center]

end OggCES.J0.UpstreamModular
