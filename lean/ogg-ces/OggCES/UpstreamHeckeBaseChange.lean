import OggCES.UpstreamHeckeChart
import OggCES.CompactFieldPullback
import OggCES.UpstreamPrincipalDivisors

/-!
# Constant extension and pullback of divisors

Orders of rational functions are unchanged by extension from ℚ to its
algebraic closure. In a commuting square of function fields this identifies
both the image place and the ramification index after extending constants.
-/

section
noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicCurve AlgebraicGeometry CompactWeil CompactChart NormalizedCharts GlobalTate FourierGalois
set_option maxHeartbeats 350000
local instance (k : Type) [Field k] [CharZero k] (n : ℕ) (h : n ≠ 0) :
    Field (field k n h) := (field k n h).toField
local instance (k : Type) [Field k] [CharZero k] (n : ℕ) (h : n ≠ 0) :
    Algebra k (field k n h) := (field k n h).toSubalgebra.algebra
set_option backward.isDefEq.respectTransparency false

variable {M N : ℕ} (hm : M ≠ 0) (hn : N ≠ 0)


local notation "Km" => field ℚ M hm
local notation "Kn" => field ℚ N hn
local notation "Em" => field Constants M hm
local notation "En" => field Constants N hn

/-- Projection to the rational center leaves the order of a rational unit unchanged. -/
theorem ord_constant_extension (v : Place Constants En) (u : Knˣ) :
    v.ord (rationalInclusion Constants N hn u.val) =
      fourierPrincipal ℚ N hn (.ofMul u) (closedProjection Constants N hn (center hn v)) := by
  let u' := Units.map (rationalInclusion Constants N hn).toMonoidHom u
  have e := (extends_iff_pullback_eq N hn _ _).mp (extends_principal N hn u)
  exact (center_order hn v u').trans (DFunLike.congr_fun e (center hn v)).symm

variable (i : field ℚ M hm →+* field ℚ N hn) (hi : i.Finite)
  (φ : field Constants M hm →ₐ[Constants] field Constants N hn) (hφ : φ.toRingHom.IsIntegral)
  (square : ∀ x : field ℚ M hm,
    φ (rationalInclusion Constants M hm x) = rationalInclusion Constants N hn (i x))

include square in
theorem restricted_center_index (v : Place Constants En) :
    let y := closedProjection Constants N hn (center hn v)
    CompactFieldPullback.image hm hn i hi y =
        closedProjection Constants M hm (center hm (v.restrictAlong φ hφ)) ∧
      CompactFieldPullback.index hm hn i hi y = v.ramificationIndexAlong φ := by
  have positive : 0 < v.ramificationIndexAlong φ := by
    let := algebraAlong φ
    have := isScalarTower_along φ
    have := isIntegral_along φ hφ
    exact v.ramificationIndex_pos (F := Em)
  apply CompactFieldPullback.unique_image_index hm hn i hi _ _ _ (by exact_mod_cast positive)
  intro u
  calc
    _ = v.ord (rationalInclusion Constants N hn (i u.val)) :=
      (ord_constant_extension hn v (Units.map i.toMonoidHom u)).symm
    _ = v.ord (φ (rationalInclusion Constants M hm u.val)) := congrArg v.ord (square u.val).symm
    _ = _ := (v.ord_restrictAlong φ hφ _).trans
      (congrArg (fun t : ℤ ↦ (v.ramificationIndexAlong φ : ℤ) * t)
        (ord_constant_extension hm (v.restrictAlong φ hφ) u))

include square in
/-- The geometric pullback along the upper field map is the extension of
the full compact rational pullback, including all boundary multiplicities. -/
theorem geometric_pullback_eq (D : Weil (model ℚ M hm)) :
    letI := hasPrincipalDivisors Constants hn
    divisorEquiv hn (Divisor.pullbackAlong φ hφ ((divisorEquiv hm).symm (pullback Constants M hm D))) =
      pullback Constants N hn (CompactFieldPullback.pull hm hn i hi D) := by
  let := hasPrincipalDivisors Constants hn
  ext y
  obtain ⟨v, rfl⟩ := center_surjective hn y
  let v' := v.restrictAlong φ hφ
  obtain ⟨image, index⟩ := restricted_center_index hm hn i hi φ hφ square v
  rw [divisorEquiv_apply_center, Divisor.pullbackAlong_apply, pullback_apply]
  have eval := divisorEquiv_apply_center hm ((divisorEquiv hm).symm (pullback Constants M hm D)) v'
  rw [AddEquiv.apply_symm_apply, pullback_apply] at eval
  change _ * _ = CompactFieldPullback.index hm hn i hi _ * D (CompactFieldPullback.image hm hn i hi _)
  rw [image, index, ← eval]

end OggCES.J0.UpstreamModular
