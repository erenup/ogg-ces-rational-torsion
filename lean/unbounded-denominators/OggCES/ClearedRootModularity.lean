module

public import OggCES.MeromorphicModularity

/-! # Modularity of a holomorphic extension after clearing poles

At a cancelled pole the pointwise product of the chosen representatives
can differ from its holomorphic extension. The slash transformation law
and the cusp expansions both descend through equality of punctured germs.
-/

@[expose] public section
noncomputable section

namespace OggCES.J0.TraceCongruence

open Filter Function UpperHalfPlane ModularForm CongruenceSubgroup
open scoped Topology Manifold MatrixGroups

private theorem analytic_lift {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

theorem slash_product_germ {k : ℤ} {F d R : ℍ → ℂ}
    (product : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z : ℂ)] (d ∘ ofComplex) * (R ∘ ofComplex))
    (g : SL(2,ℤ)) (z : ℍ) : (F ∣[k] g) ∘ ofComplex =ᶠ[𝓝[≠] (z : ℂ)]
      ((d ∣[k] g) ∘ ofComplex) * ((R ∣[(0 : ℤ)] g) ∘ ofComplex) := by
  filter_upwards [(meromorphicRootMobius_punctured g z).eventually (product (g • z))] with x hx
  simp only [Function.comp_apply, Pi.mul_apply, meromorphicRootMobius, ofComplex_apply] at hx
  simp only [Function.comp_apply, Pi.mul_apply, SL_slash_apply, neg_zero, zpow_zero, mul_one, hx]
  ring

/-- A holomorphic periodic function equal as interior germs to a meromorphic cusp
expression has that meromorphic cusp germ, even when their assigned pole values differ. -/
theorem meromorphicInParameter_of_germs {F : ℍ → ℂ} (hol : MDiff F) {w : ℕ} (hw : 0 < w)
    (period : Periodic (F ∘ ofComplex) (w : ℝ)) {A : ℂ → ℂ} (mer : MeromorphicAt A 0)
    (germ : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z : ℂ)] A ∘ Periodic.qParam (w : ℝ)) :
    MeromorphicInParameter w F := by
  apply meromorphicInParameter_of_cuspFunction hw period
  apply (MeromorphicAt.meromorphicAt_congr (g := A) ?_).mpr mer
  have hr : (0 : ℝ) < w := by exact_mod_cast hw
  have disc : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds (by
      simpa [Metric.ball, dist_zero_right] using (Metric.ball_mem_nhds (0 : ℂ) one_pos))
  filter_upwards [self_mem_nhdsWithin, disc, mer.eventually_analyticAt] with q hq hn hA
  let x := Periodic.invQParam (w : ℝ) q
  have hx : 0 < x.im := Periodic.im_invQParam_pos_of_norm_lt_one hr hn hq
  let z : ℍ := ⟨x, hx⟩
  have inverse : Periodic.qParam (w : ℝ) x = q := Periodic.qParam_right_inv hr.ne' hq
  have hcomp : AnalyticAt ℂ (A ∘ Periodic.qParam (w : ℝ)) x :=
    (inverse ▸ hA).comp ((Periodic.differentiable_qParam :
      Differentiable ℂ (Periodic.qParam (w : ℝ))).analyticAt x)
  have eqn := (((analytic_lift hol z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hcomp.continuousAt).mp (germ z)).eq_of_nhds
  rw [cuspFunction, Periodic.cuspFunction_eq_of_ne_zero _ _ hq]
  change F (ofComplex x) = A (Periodic.qParam (w : ℝ) x) at eqn
  change F (ofComplex x) = A q
  exact eqn.trans (congrArg A inverse)

/-- The principal level for the clearing form intersects the finite-index invariance
group for the root. The holomorphic extension of their product is a weakly holomorphic
form on that intersection, with positive integral cusp widths. -/
theorem weakForms_of_cleared_germs {H : Subgroup SL(2,ℤ)} (fi : H.FiniteIndex)
    {M : ℕ} (hM : 0 < M) {k : ℤ} {R d F : ℍ → ℂ}
    (invR : ∀ g ∈ H, R ∣[(0 : ℤ)] g = R)
    (invd : ∀ g ∈ Gamma M, d ∣[k] g = d)
    (cuspsR : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (R ∣[(0 : ℤ)] g))
    (cuspsd : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (d ∣[k] g))
    (hol : MDiff F)
    (product : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z : ℂ)] (d ∘ ofComplex) * (R ∘ ofComplex)) :
    (H ⊓ Gamma M).FiniteIndex ∧
      ∃ w : SL(2,ℤ) → ℕ, (∀ g, 0 < w g) ∧ F ∈ weakForms (H ⊓ Gamma M) k w := by
  let _ : NeZero M := ⟨hM.ne'⟩
  have fi' : (H ⊓ Gamma M).FiniteIndex := inferInstance
  have holg (g : SL(2,ℤ)) : MDiff (F ∣[k] g) := hol.slash k (g : GL (Fin 2) ℝ)
  have inv (g : SL(2,ℤ)) (hg : g ∈ H ⊓ Gamma M) : F ∣[k] g = F := by
    funext z
    have sg := slash_product_germ (k := k) product g z
    rw [invR g hg.1, invd g hg.2] at sg
    have h := (((analytic_lift (holg g) z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (analytic_lift hol z).continuousAt).mp (sg.trans (product z).symm)).eq_of_nhds
    simpa only [Function.comp_apply, ofComplex_apply] using h
  choose u hu per using exists_periodic_slash fi' inv
  choose v hv cuspR using cuspsR
  choose w hw cuspd using cuspsd
  let width (g : SL(2,ℤ)) := (v g * w g) * u g
  have pos (g : SL(2,ℤ)) : 0 < width g := Nat.mul_pos (Nat.mul_pos (hv g) (hw g)) (hu g)
  refine ⟨fi', width, pos, hol, inv, fun g ↦ ?_⟩
  have multiple : v g * w g ∣ width g := dvd_mul_right _ _
  obtain ⟨A, merA, valA⟩ := (cuspR g).of_dvd (pos g) ((dvd_mul_right _ _).trans multiple)
  obtain ⟨B, merB, valB⟩ := (cuspd g).of_dvd (pos g) ((dvd_mul_left _ _).trans multiple)
  refine meromorphicInParameter_of_germs (holg g) (pos g) ?_ (merB.mul merA) ?_
  · simpa only [width, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
      using (per g).nat_mul (v g * w g)
  · intro z
    filter_upwards [slash_product_germ (k := k) product g z,
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with x hx posx
    simp only [Function.comp_apply, Pi.mul_apply] at hx ⊢
    rw [hx, valB, valA]
    simp [ofComplex_apply_of_im_pos posx]

end OggCES.J0.TraceCongruence
