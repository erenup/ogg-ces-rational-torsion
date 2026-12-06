import OggCES.AnalyticGammaZeroField
import OggCES.PoleClearing

/-! # Meromorphic Γ₀(N) functions with finite algebraic j-support -/

section
noncomputable section

namespace OggCES.J0

open Polynomial Filter Function UpperHalfPlane
open scoped Topology MatrixGroups Manifold

private theorem periodic_J_translation {f : ℍ → ℂ} {h : ℝ} (hf : ∀ τ : ℍ, f (h +ᵥ τ) = f τ) :
    Periodic (f ∘ ofComplex) h := by
  intro w
  by_cases hw : 0 < w.im
  · have hwh : 0 < (w + h).im := by simp [hw]
    simp only [comp_apply, ofComplex_apply_of_im_pos hwh, ofComplex_apply_of_im_pos hw]
    convert hf ⟨w, hw⟩ using 2
    ext
    simp [add_comm]
  · have : (w + h).im ≤ 0 := by simpa using not_lt.mp hw
    simp [comp_apply, ofComplex_apply_of_im_nonpos this,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

private theorem analytic_lift_of_hol {f : ℍ → ℂ} (h : MDiff f) (z : ℍ) :
    AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem eventually_polynomial_J_ne_zero {P : ℂ[X]} (hp : P ≠ 0) (z : ℍ) :
    ∀ᶠ x in 𝓝[≠] (z:ℂ), P.eval (analyticJ (ofComplex x)) ≠ 0 := by
  apply not_frequently.mp
  intro h
  have hol : AnalyticOnNhd ℂ (P.eval ∘ analyticJ ∘ ofComplex) {t | 0 < t.im} := fun t ht ↦
    (P.differentiable.analyticAt _).comp (analytic_lift_of_hol analyticJ_holomorphic ⟨t,ht⟩)
  have e := hol.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_im_gt 0).isPreconnected z.im_pos h
  obtain ⟨w,hw⟩ := exists_polynomial_analyticJ_ne_zero hp
  exact hw (by simpa [Function.comp_def] using e w.im_pos)

theorem polynomial_eval_meromorphicAt_zero (P : ℂ[X]) {F : ℂ → ℂ} (hf : MeromorphicAt F 0) :
    MeromorphicAt (fun x ↦ P.eval (F x)) 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [eval_add] using! hP.add hQ
  | monomial i c => simpa only [eval_monomial] using! (MeromorphicAt.const c (0:ℂ)).mul (hf.pow i)

theorem cusp_J_meromorphic (N : ℕ) (hn : 0 < N) : MeromorphicAt (cuspFunction N analyticJ) 0 := by
  have per : Periodic (analyticJ ∘ ofComplex) 1 := periodic_J_translation fun z ↦ by
    rw [← modular_T_smul]
    exact analyticJ_invariant _ z
  have eqJ : cuspFunction 1 analyticJ =ᶠ[𝓝[≠] 0] analyticJUnit / id := analyticJ_cusp_eq
  have hJ : MeromorphicAt (cuspFunction 1 analyticJ) 0 :=
    (MeromorphicAt.meromorphicAt_congr (g := analyticJUnit / id) eqJ).mpr
      (analyticJUnit_analytic.meromorphicAt.div analyticAt_id.meromorphicAt)
  have mer : MeromorphicAt (cuspFunction 1 analyticJ) ((0:ℂ)^N) := by simpa [zero_pow hn.ne'] using hJ
  exact (MeromorphicAt.meromorphicAt_congr (cuspFunction_nat_width hn per)).mpr (mer.comp_analyticAt
    (g := fun q : ℂ ↦ q^N) (by fun_prop))

/-- Evaluate a bivariate polynomial in the two actual functions defining the plane model. -/
def evaluateOnGammaZero {N : ℕ} (hn : 0 < N) (P : ℂ[X][X]) (z : ℍ) : ℂ :=
  (P.map (Polynomial.evalRingHom (analyticJ z))).eval (analyticJ (dilatePoint N hn z))

theorem evaluateOnGammaZero_holomorphic {N : ℕ} (hn : 0 < N) (P : ℂ[X][X]) : MDiff (evaluateOnGammaZero hn P) := by
  have hj := analyticJ_holomorphic.comp (dilate_mdifferentiable N hn)
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [show evaluateOnGammaZero hn (P + Q) = evaluateOnGammaZero hn P + evaluateOnGammaZero hn Q by ext; simp [evaluateOnGammaZero]]
    exact hP.add hQ
  | monomial i c =>
    have hc : MDiff (fun z : ℍ ↦ c.eval (analyticJ z)) := fun z ↦
      (c.differentiable.differentiableAt.mdifferentiableAt).comp z (analyticJ_holomorphic z)
    rw [show evaluateOnGammaZero hn (monomial i c) = (fun z : ℍ ↦ c.eval (analyticJ z)) * (analyticJ ∘ dilatePoint N hn)^i by ext; simp [evaluateOnGammaZero,Polynomial.map_monomial]]
    exact hc.mul (hj.pow i)

/-- A meromorphic modular function with finite algebraic j-support for its
poles is a rational function of j and j(Nz), as germs even at poles. -/
theorem gammaZero_meromorphic_function_rational (N : ℕ) [NeZero N] {R : ℂ → ℂ}
    (normal : MeromorphicNFOn R {z | 0 < z.im})
    (inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, R ((g • z : ℍ):ℂ) = R z)
    (cusps : ∀ g : SL(2,ℤ), MeromorphicAt (cuspFunction N (fun z : ℍ ↦ R ((g • z : ℍ):ℂ))) 0)
    (s : Finset ℂ) (m : ℂ → ℕ) (alg : ∀ a ∈ s, IsAlgebraic ℤ a)
    (support : ∀ z : ℍ, analyticJ z ∉ s → 0 ≤ meromorphicOrderAt R (z:ℂ))
    (bound : ∀ z : ℍ, analyticJ z ∈ s → 0 ≤ (m (analyticJ z) : WithTop ℤ) + meromorphicOrderAt R (z:ℂ)) :
    let hn := Nat.pos_of_ne_zero (NeZero.ne N)
    ∃ A B : ℂ[X][X], (∃ z : ℍ, evaluateOnGammaZero hn B z ≠ 0) ∧
      ∀ z : ℍ, R =ᶠ[𝓝[≠] (z:ℂ)] (evaluateOnGammaZero hn A / evaluateOnGammaZero hn B) ∘ ofComplex := by
  classical
  let hn := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨P,F,hP,hF,eqF⟩ := PoleClearing.exists_holomorphic_clearing normal.meromorphicOn s m alg support bound
  let p := P.map (Int.castRingHom ℂ)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hP
  let D := fun z : ℍ ↦ (PoleClearing.denominator z)^P.natDegree
  have dn (z : ℍ) : D z ≠ 0 := pow_ne_zero _ (PoleClearing.denominator_eq z ▸ mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero z))
  let G := fun z : ℍ ↦ F z / D z
  have hFh : MDiff (fun z : ℍ ↦ F z) := fun z ↦
    (hF (z:ℂ) z.im_pos).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z)
  have hol : MDiff G := hFh.div (PoleClearing.denominator.holo'.pow _) dn
  have germ (z : ℍ) : G ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] fun x ↦ p.eval (analyticJ (ofComplex x))*R x := by
    filter_upwards [eqF z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with x hx hpos
    change F x = PoleClearing.clearingForm P (ofComplex x) * R x at hx
    change F (ofComplex x : ℂ) / D (ofComplex x) = _
    rw [ofComplex_apply_of_im_pos hpos,hx,PoleClearing.clearingForm_apply,← Polynomial.eval_map]
    rw [ofComplex_apply_of_im_pos hpos]
    change D ⟨x,hpos⟩ * p.eval (analyticJ ⟨x,hpos⟩) * R x / D ⟨x,hpos⟩ = _
    rw [mul_assoc,mul_div_cancel_left₀ _ (dn ⟨x,hpos⟩)]
  have agree (z : ℍ) (hz : analyticJ z ∉ s) : G z = p.eval (analyticJ z)*R z := by
    have ha := ((normal z.im_pos).meromorphicOrderAt_nonneg_iff_analyticAt).mp (support z hz)
    have hb := ((p.differentiable.analyticAt _).comp (analytic_lift_of_hol analyticJ_holomorphic z)).mul ha
    have h := (((analytic_lift_of_hol hol z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hb.continuousAt).mp (germ z)).eq_of_nhds
    simpa [Function.comp_def] using h
  have avoid (z : ℍ) : ∀ᶠ x in 𝓝[≠] (z:ℂ), analyticJ (ofComplex x) ∉ s := by
    have e : ∀ a : s, ∀ᶠ x in 𝓝[≠] (z:ℂ), analyticJ (ofComplex x) ≠ (a:ℂ) := fun a ↦ by
      simpa [sub_ne_zero] using eventually_polynomial_J_ne_zero (P := X-C (a:ℂ)) (X_sub_C_ne_zero _) z
    filter_upwards [eventually_all.mpr e] with x hx
    exact fun h ↦ hx ⟨_,h⟩ rfl
  have fixed (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) : G (g • z) = G z := by
    let GG := fun u : ℍ ↦ G (g • u)
    have hgHol : MDiff GG := hol.comp (mdifferentiable_smul (g := (g : GL (Fin 2) ℝ)) (by
      change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ _).det : ℝ)
      rw [Matrix.SpecialLinearGroup.det_mapGL]
      exact zero_lt_one))
    have he : GG ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] G ∘ ofComplex := by
      filter_upwards [avoid z] with x hx
      change G (g • ofComplex x) = G (ofComplex x)
      rw [agree _ (by rwa [analyticJ_invariant]),agree _ hx,inv _ hg,analyticJ_invariant]
    have val := (((analytic_lift_of_hol hgHol z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (analytic_lift_of_hol hol z).continuousAt).mp he).eq_of_nhds
    simpa [GG,Function.comp_def] using val
  have mer (g : SL(2,ℤ)) : MeromorphicAt (cuspFunction N (fun z : ℍ ↦ G (g • z))) 0 := by
    let u := fun q : ℂ ↦ ofComplex (Periodic.invQParam N q)
    have hr : (0:ℝ)<N := by exact_mod_cast hn
    have hlim : Tendsto u (𝓝[≠] 0) atImInfty := tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hr)
    have ev := (analyticJ_tendsto_cofinite.comp hlim).eventually s.finite_toSet.compl_mem_cofinite
    apply (MeromorphicAt.meromorphicAt_congr _).mpr ((polynomial_eval_meromorphicAt_zero p (cusp_J_meromorphic N hn)).mul (cusps g))
    filter_upwards [ev,self_mem_nhdsWithin] with q hq hq0
    simp only [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ (show q ≠ 0 from hq0),Function.comp_apply,Pi.mul_apply]
    change G (g • u q) = p.eval (analyticJ (u q)) * R ((g • u q : ℍ):ℂ)
    rw [agree _ (by rw [analyticJ_invariant]; exact hq),analyticJ_invariant]
  obtain ⟨A,B,⟨w,hw⟩,rat⟩ := gammaZero_holomorphic_function_rational N hol fixed mer
  change evaluateOnGammaZero hn B w ≠ 0 at hw
  change ∀ z : ℍ, G z * evaluateOnGammaZero hn B z = evaluateOnGammaZero hn A z at rat
  have nonvanish (z : ℍ) : ∀ᶠ x in 𝓝[≠] (z:ℂ), evaluateOnGammaZero hn B (ofComplex x) ≠ 0 := by
    apply not_frequently.mp
    intro h
    have hb : AnalyticOnNhd ℂ (evaluateOnGammaZero hn B ∘ ofComplex) {t | 0 < t.im} := fun x hx ↦
      analytic_lift_of_hol (evaluateOnGammaZero_holomorphic hn B) ⟨x,hx⟩
    have e := hb.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_im_gt 0).isPreconnected z.im_pos h
    exact hw (by simpa [Function.comp_def] using e w.im_pos)
  have den (z : ℍ) : evaluateOnGammaZero hn (C p * B) z = p.eval (analyticJ z) * evaluateOnGammaZero hn B z := by
    simp [evaluateOnGammaZero]
  refine ⟨A,C p * B,?_,fun z ↦ ?_⟩
  · obtain ⟨x,hp',hb⟩ := ((eventually_polynomial_J_ne_zero hp w).and (nonvanish w)).exists
    exact ⟨ofComplex x,den _ ▸ mul_ne_zero hp' hb⟩
  · filter_upwards [germ z,eventually_polynomial_J_ne_zero hp z,nonvanish z] with x hx hp' hb
    change R x = evaluateOnGammaZero hn A (ofComplex x) / evaluateOnGammaZero hn (C p * B) (ofComplex x)
    rw [den,← rat]
    change G (ofComplex x) = _ at hx
    rw [hx]
    field_simp

end OggCES.J0
