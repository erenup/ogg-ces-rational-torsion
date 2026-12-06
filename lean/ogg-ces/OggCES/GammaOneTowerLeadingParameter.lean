import OggCES.RationalOpenUnitShape

/-! # Reading the Puiseux order of a modular function from a local parameter -/

noncomputable section
namespace OggCES.J1.Yang

open OggCES.J0 CongruenceFourier ComplexFourier TraceCongruence RationalUnit
open Filter Function UpperHalfPlane ModularForm
open scoped MatrixGroups Manifold Topology

/-- A convergent width-w chart with leading monomial qᵇ and an analytic unit
determines the order of the actual slashed tower element. -/
theorem tower_order_of_leading_parameter (i : TowerGenerator) (nz : i.value ≠ 0) (g : SL(2,ℤ))
    {w : ℕ} (hw : 0 < w) (b : ℤ) (U : ℂ → ℂ) (an : AnalyticAt ℂ U 0) (unit : U 0 ≠ 0)
    (values : ∀ z : ℍ, i.f (g • z) = (Periodic.qParam w z)^b * U (Periodic.qParam w z)) :
    (modularSlash g i.value).val.order = (b:ℚ)/w := by
  let H (z : ℍ) := i.f (g • z)
  let A (q : ℂ) := q^b*U q
  have mer : MeromorphicAt A 0 := (analyticAt_id.meromorphicAt.zpow b).mul an.meromorphicAt
  have slash : i.f ∣[(0:ℤ)] g = H := by simp [SL_slash_def,H]
  have par : MeromorphicInParameter w (i.f ∣[(0:ℤ)] g) := by rw [slash]; exact ⟨A,mer,values⟩
  obtain ⟨v,rep⟩ := meromorphic_slash_representative i.modular i.width.property i.represents g hw par
  let j : TowerGenerator := ⟨⟨w,hw⟩,i.f ∣[(0:ℤ)] g,congruence_slash i.modular g,v.val,rep⟩
  have e : j.value = modularSlash g i.value := by rw [modularSlash_value]; exact generator_value_eq_of_eq rfl
  have vn : v.val ≠ 0 := by
    intro z
    apply ((map_ne_zero (modularSlash g)).mpr nz)
    rw [← e]
    apply Subtype.ext
    change embedAt hw v.val = 0
    rw [z,map_zero]
  have germ : cuspFunction w H =ᶠ[𝓝[≠] (0:ℂ)] A := by
    have wp : (0:ℝ) < w := by exact_mod_cast hw
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq small
    have ne : q ≠ 0 := nq
    have im := Periodic.im_invQParam_pos_of_norm_lt_one (h:=(w:ℝ)) wp
      (by simpa [Metric.mem_ball,dist_zero_right] using small) ne
    rw [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ ne]
    change i.f (g • ofComplex (Periodic.invQParam w q)) = _
    rw [values,ofComplex_apply_of_im_pos im,Periodic.qParam_right_inv wp.ne' ne]
  rw [slash] at rep
  obtain ⟨t,order,chart⟩ := order_comparison hw rep vn ((MeromorphicAt.meromorphicAt_congr germ).mpr mer)
  have ab : meromorphicOrderAt A 0 = b := (meromorphicOrderAt_eq_int_iff mer).mpr
    ⟨U,an,unit,Eventually.of_forall fun q ↦ by simp [A,smul_eq_mul]⟩
  have eqn : t = b := WithTop.coe_injective ((order.symm.trans (meromorphicOrderAt_congr germ)).trans ab)
  exact (congrArg (fun y : tower ↦ y.val.order) e.symm).trans (eqn ▸ chart)

end OggCES.J1.Yang

