import OggCES.JQuotientCusp
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Complex.OpenMapping

/-! The modular j-function is proper and open on the quotient of the
upper half-plane by integral changes of basis. -/

section
noncomputable section
namespace OggCES.J0.JUniformization
open Complex UpperHalfPlane Matrix ModularGroup Set Filter Function Topology
open scoped Modular MatrixGroups Topology Manifold

abbrev Space := Quotient (MulAction.orbitRel SL(2,ℤ) ℍ)
def project : ℍ → Space := Quotient.mk _
theorem project_surjective : Surjective project := Quotient.mk_surjective
local instance : ContinuousConstSMul SL(2,ℤ) ℍ :=
  ⟨fun g ↦ continuous_const_smul (SpecialLinearGroup.mapGL ℝ g)⟩
theorem project_open : IsOpenMap project := isOpenMap_quotient_mk'_mul
theorem project_continuous : Continuous project := continuous_quot_mk

theorem orbit_iff {z w : ℍ} : project z=project w ↔ ∃ g : SL(2,ℤ), g • z=w := by
  constructor
  · intro e
    exact Quotient.exact e.symm
  · intro h
    exact (Quotient.sound h).symm

def coordinate : Space → ℂ := Quotient.lift analyticJ (by
  rintro z w ⟨g,eg⟩
  exact eg ▸ analyticJ_invariant g w)

theorem coordinate_project (z : ℍ) : coordinate (project z)=analyticJ z := rfl
theorem coordinate_continuous : Continuous coordinate := continuous_quot_lift _ analyticJ_holomorphic.continuous
theorem coordinate_surjective : Surjective coordinate := fun y ↦ by
  obtain ⟨z,hz⟩ := analyticJ_surjective y
  exact ⟨project z,hz⟩

theorem upper_properAction : ProperSMul SL(2,ℤ) ℍ := by
  apply properSMul_of_isClosedEmbedding (G:=SL(2,ℝ)) (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))
    Real.isClosedEmbedding_intCast.specialLinearGroup_map
  intro g z
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
  simp

instance : T2Space Space := letI := upper_properAction; inferInstanceAs (T2Space (Quotient _))

theorem coordinate_proper : IsProperMap coordinate := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨coordinate_continuous,?_⟩
  intro S c
  obtain ⟨B,bound⟩ := c.bddAbove_image continuous_norm.continuousOn
  obtain ⟨Y,large⟩ := norm_large B
  apply ((isCompact_truncatedFundamentalDomain Y).image project_continuous).of_isClosed_subset
    (c.isClosed.preimage coordinate_continuous)
  intro t ht
  obtain ⟨z,rfl⟩ := project_surjective t
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  have ev : analyticJ (g • z)∈S := analyticJ_invariant g z ▸ ht
  have small : (g • z:ℍ).im≤Y := le_of_not_gt (fun h ↦ (not_lt_of_ge (bound ⟨_,ev,rfl⟩)) (large _ h.le))
  exact ⟨g • z,⟨hg,small⟩,(orbit_iff.mpr ⟨g,rfl⟩).symm⟩

theorem analyticJ_open : IsOpenMap analyticJ := by
  let j := analyticJ ∘ ofComplex
  have an : AnalyticOnNhd ℂ j upperHalfPlaneSet := fun _ h ↦
    (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds h)
  have conn : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have many : ¬∃ w, ∀ z ∈ upperHalfPlaneSet, j z=w := by
    rintro ⟨w,hw⟩
    obtain ⟨z,ez⟩ := analyticJ_surjective (w+1)
    have h := hw (z:ℂ) z.im_pos
    simp only [j,Function.comp_apply,ofComplex_apply,ez] at h
    exact one_ne_zero (add_eq_left.mp h)
  have op := (an.is_constant_or_isOpen conn).resolve_left many
  intro s hs
  have e : j '' (((↑) : ℍ → ℂ) '' s) = analyticJ '' s := by
    ext x
    simp [j,Set.mem_image,Function.comp_def]
  rw [← e]
  exact op _ (fun _ ⟨z,_,e⟩ ↦ e ▸ z.im_pos) (isOpenEmbedding_coe.isOpenMap _ hs)

theorem coordinate_open : IsOpenMap coordinate := by
  intro s hs
  have equal : coordinate '' s = analyticJ '' (project ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨z,rfl⟩ := project_surjective t
      exact ⟨z,ht,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨project z,hz,rfl⟩
  rw [equal]
  exact analyticJ_open _ (hs.preimage project_continuous)

end OggCES.J0.JUniformization
