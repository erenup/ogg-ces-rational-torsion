import OggCES.Compat.UpperHalfPlanePeriod

import OggCES.ArchOrbitInitialGerm

/-! Recover the full Fourier expansion at its original width from one
analytically continued germ of a globally holomorphic function. -/

section
noncomputable section
namespace OggCES.J0.ArchConvergence
open UpperHalfPlane Filter Function TraceCongruence LaurentEvaluation
open scoped MatrixGroups Manifold Topology

private theorem regular_eval {u : Series} {q b : ℂ} (h : HasSum (fun n : ℕ ↦ u.coeff n*q^n) b) :
    Evaluates (u : LaurentSeries ℂ) q b := by
  apply (Int.ofNat_injective.hasSum_iff _).mp
  · exact h.congr_fun fun n ↦ by simp [PowerSeries.coeff_coe]
  · intro i hi
    have ni : i < 0 := by
      by_contra! pos
      exact hi ⟨i.toNat,Int.toNat_of_nonneg pos⟩
    simp [PowerSeries.coeff_coe,ni]

/-- A globally holomorphic function agreeing with the Fourier sum near *one*
point inside its original cusp disk has the same Fourier expansion everywhere
on the upper half-plane, with exactly the same coefficients and width. -/
theorem expansion_of_germ {h : ℕ} (hh : 0 < h) (a : ℕ → ℂ) {G : ℍ → ℂ} (hg : MDiff G)
    {U : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (an : AnalyticOnNhd ℂ U (Metric.ball 0 r))
    (sum : ∀ z : ℍ, ‖Periodic.qParam h z‖ < r → HasSum (fun n ↦ a n * (Periodic.qParam h z)^n) (U (Periodic.qParam h z)))
    (z₀ : ℍ) (inside : ‖Periodic.qParam h z₀‖ < r)
    (germ : G ∘ ofComplex =ᶠ[𝓝 (z₀:ℂ)] U ∘ Periodic.qParam h) : Expansion h a G := by
  classical
  let c := -(h:ℝ)*Real.log r/(2*Real.pi)
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have rad : Real.exp (-2*Real.pi*c/h) = r := by
    rw [show -2*Real.pi*c/h = Real.log r by dsimp [c]; field_simp [Real.pi_ne_zero,hp.ne'], Real.exp_log hr]
  have small (w : ℂ) : ‖Periodic.qParam h w‖ < r ↔ c < w.im := by
    rw [← rad]
    exact Periodic.norm_qParam_lt_iff hp c w
  let D := {w : ℂ | max 0 c < w.im}
  let F := G ∘ ofComplex
  have hol : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.im} := fun w hw ↦
    (UpperHalfPlane.mdifferentiable_iff.mp hg).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have zmem : (z₀:ℂ) ∈ D := max_lt z₀.im_pos ((small _).mp inside)
  have nh : D ∈ 𝓝 (z₀:ℂ) := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds zmem
  have analyticQ (w : ℂ) : AnalyticAt ℂ (Periodic.qParam (h:ℝ)) w := by
    unfold Periodic.qParam
    fun_prop
  have fD : AnalyticOnNhd ℂ F D := fun w hw ↦ hol w (show 0 < w.im from (le_max_left 0 c).trans_lt hw)
  have sD : AnalyticOnNhd ℂ (U ∘ Periodic.qParam h) D := fun w hw ↦
    (an _ (mem_ball_zero_iff.mpr ((small w).mpr ((le_max_right 0 c).trans_lt hw)))).comp (analyticQ w)
  have same : Set.EqOn F (U ∘ Periodic.qParam h) D :=
    fD.eqOn_of_preconnected_of_frequently_eq sD (convex_halfSpace_im_gt _).isPreconnected zmem
      ((germ.filter_mono nhdsWithin_le_nhds).frequently)
  have qper (w : ℂ) : Periodic.qParam h (w+(h:ℝ)) = Periodic.qParam h w := by
    have t : 2*(Real.pi:ℂ)*Complex.I*(w+(h:ℝ))/(h:ℝ) =
        2*(Real.pi:ℂ)*Complex.I*w/(h:ℝ)+2*Real.pi*Complex.I := by
      rw [mul_add,add_div,mul_div_cancel_right₀ _ (show ((h:ℝ):ℂ) ≠ 0 by exact_mod_cast hh.ne')]
    simp only [Periodic.qParam,t,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  let T (w : ℂ) := w+(h:ℝ)
  have trans (w : ℂ) : (T w).im = w.im := by simp [T]
  have sh : AnalyticOnNhd ℂ (F ∘ T) {w : ℂ | 0 < w.im} := fun w hw ↦
    (hol (T w) (by simpa [trans] using hw)).comp (analyticAt_id.add analyticAt_const)
  have per : Periodic (G ∘ ofComplex) (h:ℝ) := by
    have localEq : F ∘ T =ᶠ[𝓝 (z₀:ℂ)] F := by
      filter_upwards [nh] with w hw
      have hT : T w ∈ D := by simpa only [D,Set.mem_ofPred_eq,trans] using hw
      simpa only [comp_apply,T,qper] using (same hT).trans (by simpa only [comp_apply,T,qper] using (same hw).symm)
    have eq := sh.eqOn_of_preconnected_of_frequently_eq hol (convex_halfSpace_im_gt 0).isPreconnected z₀.im_pos
      (localEq.filter_mono nhdsWithin_le_nhds).frequently
    apply OggCES.Compat.periodic_comp_ofComplex
    intro z
    have agreeT : ofComplex (T (z:ℂ)) = (h:ℝ) +ᵥ z := by
      apply UpperHalfPlane.ext
      rw [ofComplex_apply_of_im_pos (by rw [trans]; exact z.im_pos),coe_vadd]
      exact add_comm _ _
    simpa only [F,comp_apply,agreeT,ofComplex_apply] using eq z.im_pos
  have agree : G =ᶠ[atImInfty] fun z : ℍ ↦ U (Periodic.qParam h z) := by
    apply (atImInfty_mem _).mpr
    refine ⟨max 0 c+1,fun z hz ↦ ?_⟩
    have mem : (z:ℂ) ∈ D := by change max 0 c < z.im; linarith
    change G z = U _
    simpa only [F,comp_apply,ofComplex_apply] using same mem
  have tend : Tendsto G atImInfty (𝓝 (U 0)) :=
    (tendsto_congr' agree).mpr <| (an 0 (Metric.mem_ball_self hr)).continuousAt.tendsto.comp (qParam_tendsto_atImInfty hp)
  have bdd : IsBoundedAtImInfty G := by
    apply isBoundedAtImInfty_iff.mpr
    have lim := tend.norm.eventually_lt_const (show ‖U 0‖ < ‖U 0‖+1 by linarith)
    obtain ⟨A,ha⟩ := (atImInfty_mem _).mp lim
    exact ⟨_,A,fun z hz ↦ (ha z hz).le⟩
  let u : Series := PowerSeries.mk a
  let V := qExpansion (h:ℝ) G
  have eq : V = u := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_germ
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) (lt_min hr zero_lt_one))] with q nq hq
    have nq' : q ≠ 0 := nq
    obtain ⟨qr,q1⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hq)
    let z : ℍ := ⟨Periodic.invQParam h q,Periodic.im_invQParam_pos_of_norm_lt_one hp q1 nq'⟩
    have qz : Periodic.qParam h z = q := Periodic.qParam_right_inv hp.ne' nq'
    have smallz : ‖Periodic.qParam h z‖ < r := qz ▸ qr
    have mem : (z:ℂ) ∈ D := max_lt z.im_pos ((small _).mp smallz)
    have s : G z = U q := by simpa only [F,comp_apply,ofComplex_apply,qz] using same mem
    have eV : Evaluates (V : LaurentSeries ℂ) q (G z) := regular_eval <| by
      simpa only [V,qz,smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion hp per hg bdd z
    have eu : Evaluates (u : LaurentSeries ℂ) q (G z) := regular_eval <| by
      simpa only [u,PowerSeries.coeff_mk,qz,s] using sum z smallz
    simpa using eV.sub eu
  intro z
  have v := UpperHalfPlane.hasSum_qExpansion hp per hg bdd z
  change HasSum (fun n : ℕ ↦ V.coeff n • (Periodic.qParam h z)^n) (G z) at v
  simpa only [eq,u,PowerSeries.coeff_mk,smul_eq_mul] using v

end OggCES.J0.ArchConvergence
