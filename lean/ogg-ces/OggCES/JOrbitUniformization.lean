import OggCES.JQuotientProper
import OggCES.UnivalentProperMap
import Mathlib.Analysis.Normed.Module.Connected

/-! The j-coordinate identifies the analytic modular quotient with the
complex affine line, including the two elliptic fibers. -/

section
noncomputable section
namespace OggCES.J0.JUniformization
open Complex UpperHalfPlane ModularForm EisensteinSeries Set Filter Function
open scoped MatrixGroups Topology Manifold

private def exceptional : Set ℂ := {0,1728}
private theorem ordinary_chart {z : ℍ} (ok : analyticJ z∉exceptional) :
    ∃ U : Set Space, IsOpen U ∧ project z∈U ∧ InjOn coordinate U := by
  have e4 : E₄ z≠0 := fun h ↦ ok (by simp [analyticJ,h,exceptional])
  have e6 : E₆ z≠0 := by
    intro h
    have e := j_sub_1728 z
    rw [h,zero_pow (by decide : 2≠0),zero_div,sub_eq_zero] at e
    exact ok (by simp [exceptional,e])
  have an : AnalyticAt ℂ (analyticJ ∘ ofComplex) (z:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have df : deriv (analyticJ ∘ ofComplex) (z:ℂ)≠0 := by
    rw [deriv_analyticJ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)) (pow_ne_zero _ e4)) e6) (discriminant_ne_zero z)
  let G := an.hasStrictDerivAt.localInverse _ _ _ df
  have inv : ∀ᶠ x in 𝓝 (z:ℂ), G ((analyticJ ∘ ofComplex) x)=x := an.hasStrictDerivAt.eventually_left_inverse df
  have up : ∀ᶠ x : ℍ in 𝓝 z, G (analyticJ x)=(x:ℂ) := by
    simpa only [Function.comp_apply,ofComplex_apply] using continuous_coe.continuousAt.tendsto.eventually inv
  obtain ⟨V,sub,op,hz⟩ := mem_nhds_iff.mp up
  refine ⟨project '' V,project_open _ op,⟨z,hz,rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ e
  change analyticJ a=analyticJ b at e
  apply congrArg project
  exact UpperHalfPlane.ext ((sub ha).symm.trans ((congrArg G e).trans (sub hb)))

theorem coordinate_injective : Injective coordinate := by
  have cnt : exceptional.Countable := ((Set.finite_singleton (1728:ℂ)).insert 0).countable
  apply injective_of_simple_regular_fiber coordinate coordinate_open coordinate_proper.isClosedMap coordinate_surjective
    (Set.Countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) cnt).isConnected.isPreconnected
    (cnt.dense_compl ℝ)
  · intro t ht
    obtain ⟨z,rfl⟩ := project_surjective t
    exact ordinary_chart ht
  · obtain ⟨B,high⟩ := single_orbit_at_infinity
    let c : ℝ := max B 1728+1
    have cB : B<c := by dsimp [c]; linarith [le_max_left B 1728]
    have cp : 1728<c := by dsimp [c]; linarith [le_max_right B 1728]
    have nc : B<‖(c:ℂ)‖ := by rwa [Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    refine ⟨(c:ℂ),?_,?_⟩
    · change (c:ℂ)∉({0,1728}:Set ℂ)
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
      exact ⟨by exact_mod_cast (show c≠0 by linarith),by exact_mod_cast cp.ne'⟩
    · intro t s ht hs
      obtain ⟨a,rfl⟩ := project_surjective t
      obtain ⟨b,rfl⟩ := project_surjective s
      change analyticJ a=(c:ℂ) at ht
      change analyticJ b=(c:ℂ) at hs
      exact orbit_iff.mpr (high a b (ht ▸ nc) (ht.trans hs.symm))

def jHomeomorph : Space ≃ₜ ℂ :=
  (Equiv.ofBijective coordinate ⟨coordinate_injective,coordinate_surjective⟩).toHomeomorphOfContinuousOpen
    coordinate_continuous coordinate_open

theorem j_eq_iff (z w : ℍ) : analyticJ z=analyticJ w ↔ ∃ g : SL(2,ℤ), g • z=w :=
  (coordinate_injective.eq_iff (a:=project z) (b:=project w)).trans orbit_iff

end OggCES.J0.JUniformization
