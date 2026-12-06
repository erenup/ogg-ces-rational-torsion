module

public import OggCES.ComplexAnalyticClearing
public import OggCES.ArithmeticSlashOrbit

/-! A Laurent relation at a single cusp extends as a meromorphic germ to the
whole upper half plane and therefore to every cusp of the finite-index function. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open Polynomial Filter Function UpperHalfPlane ModularForm TraceCongruence LaurentEvaluation AnalyticPoles WeakOrbit
open scoped Topology MatrixGroups

theorem cusp_zero_iff {f : ℍ → ℂ} (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    {w : ℕ} (hw : 0 < w) {Y : ℂ → ℂ} (ym : MeromorphicAt Y 0)
    (val : ∀ z : ℍ, f z = Y (Periodic.qParam w z)) :
    (∀ᶠ q in 𝓝[≠] (0:ℂ), Y q = 0) ↔ ∀ z : ℍ, order f z = ⊤ := by
  have hr : (0:ℝ) < w := by exact_mod_cast hw
  constructor
  · intro germ
    have tq := (Periodic.qParam_tendsto hr).comp tendsto_coe_atImInfty
    have high : ∀ᶠ z in atImInfty, f z = 0 := (tq.eventually germ).mono fun z eqn ↦ (val z).trans eqn
    obtain ⟨y,above⟩ := (atImInfty_mem _).mp high
    let z : ℍ := ⟨⟨0,max y 0+1⟩, by dsimp; positivity⟩
    have abovez : y < (z:ℂ).im := lt_of_le_of_lt (le_max_left y 0) (lt_add_one _)
    have van : order f z = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds abovez)] with v hv vy
      apply above (ofComplex v)
      rw [ofComplex_apply_of_im_pos hv]
      exact (show y ≤ v.im from le_of_lt vy)
    have mH : MeromorphicOn (f ∘ ofComplex) {v : ℂ | 0 < v.im} := fun v hv ↦ mer ⟨v,hv⟩
    exact fun t ↦ mH.meromorphicOrderAt_eq_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
      z.im_pos t.im_pos van
  · intro van
    have high : ∀ᶠ z in atImInfty, f z = 0 := by
      filter_upwards [eventually_analytic hw (show MeromorphicInParameter w f from ⟨Y,ym,val⟩)] with z h
      by_contra ne
      have ne' : (f ∘ ofComplex) (z:ℂ) ≠ 0 := by simpa using ne
      have eqn := h.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr ne'
      change order f z = 0 at eqn
      rw [van] at eqn
      exact WithTop.top_ne_coe eqn
    have ti : Tendsto (fun q ↦ ofComplex (Periodic.invQParam w q)) (𝓝[≠] 0) atImInfty :=
      tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hr)
    filter_upwards [ti.eventually high,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q high nq small
    let z := ofComplex (Periodic.invQParam w q)
    have pos := Periodic.im_invQParam_pos_of_norm_lt_one hr (mem_ball_zero_iff.mp small) (show q ≠ 0 from nq)
    have eq : Periodic.qParam w z = q := by
      simpa only [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv hr.ne' (show q ≠ 0 from nq)
    exact eq ▸ (val z).symm.trans high

private def evalP (P : ℂ[X][X]) (j v : ℂ) := (P.map (evalRingHom j)).eval v

private theorem evalP_mer (P : ℂ[X][X]) {A B : ℂ → ℂ} {v : ℂ}
    (ma : MeromorphicAt A v) (mb : MeromorphicAt B v) :
    MeromorphicAt (fun q ↦ evalP P (A q) (B q)) v := by
  have inner (p : ℂ[X]) : MeromorphicAt (fun q ↦ p.eval (A q)) v := by
    induction p using Polynomial.induction_on' with
    | add p t hp ht => simpa only [eval_add] using! hp.add ht
    | monomial n c => simpa only [eval_monomial] using! (MeromorphicAt.const c v).mul (ma.pow n)
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simpa only [evalP,Polynomial.map_add,eval_add] using! hp.add hr
  | monomial n p => simpa only [evalP,map_monomial,eval_monomial,coe_evalRingHom] using! (inner p).mul (mb.pow n)

private theorem j_parameter {w : ℕ} (hw : 0 < w) : MeromorphicInParameter w analyticJ := by
  have one : MeromorphicInParameter 1 analyticJ := ⟨fun q ↦ analyticJUnit q / q,
    analyticJUnit_analytic.meromorphicAt.div analyticAt_id.meromorphicAt,fun z ↦ by simpa using analyticJ_eq_unit_div_q z⟩
  exact one.of_dvd hw (one_dvd _)

private theorem evalP_germ {w : ℕ} (hw : 0 < w) {J Y : ℂ → ℂ} {u : LaurentSeries ℂ}
    (jv : ∀ z : ℍ, analyticJ z = J (Periodic.qParam w z))
    (ev : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q)) (P : ℂ[X][X]) :
    ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates (LaurentDescent.eval₂vars (jAtWidth ℂ w hw) u P) q (evalP P (J q) (Y q)) := by
  filter_upwards [ev,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q eu nq small
  have hr : (0:ℝ) < w := by exact_mod_cast hw
  let z := ofComplex (Periodic.invQParam w q)
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one hr (mem_ball_zero_iff.mp small) (show q ≠ 0 from nq)
  have eq : Periodic.qParam w z = q := by
    simpa only [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv hr.ne' (show q ≠ 0 from nq)
  have ej := evaluate_j hw z
  rw [jv,eq] at ej
  exact LaurentEvaluation.eval₂vars (show q ≠ 0 from nq) ej eu P

/-- Pointwise equations at complex arguments yield formal Laurent equations,
including when the given expansion converges only near the cusp. -/
theorem formal_of_pointwise {f : ℍ → ℂ} {w : ℕ} (hw : 0 < w) {u : LaurentSeries ℂ} {Y : ℂ → ℂ}
    (val : ∀ z : ℍ, f z = Y (Periodic.qParam w z))
    (ev : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q)) (P : ℂ[X][X])
    (rel : ∀ z : ℍ, (P.map (evalRingHom (analyticJ z))).eval (f z) = 0) :
    LaurentDescent.eval₂vars (jAtWidth ℂ w hw) u P = 0 := by
  obtain ⟨J,_,jv⟩ := j_parameter hw
  apply eq_zero_of_zero_germ
  filter_upwards [evalP_germ hw jv ev P,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q e nq small
  have hr : (0:ℝ) < w := by exact_mod_cast hw
  let z := ofComplex (Periodic.invQParam w q)
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one hr (mem_ball_zero_iff.mp small) (show q ≠ 0 from nq)
  have eq : Periodic.qParam w z = q := by
    simpa only [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv hr.ne' (show q ≠ 0 from nq)
  have he := rel z
  rw [val,jv,eq] at he
  exact (show evalP P (J q) (Y q) = 0 from he) ▸ e

/-- A relation descends analytically to every slash translate, regardless
of the poles of the original upper half plane representative. -/
theorem equation_at_slash {f : ℍ → ℂ} (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    {w : ℕ} (hw : 0 < w) {u : LaurentSeries ℂ} {Y : ℂ → ℂ} (ym : MeromorphicAt Y 0)
    (val : ∀ z : ℍ, f z = Y (Periodic.qParam w z))
    (ev : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q)) (P : ℂ[X][X])
    (rel : LaurentDescent.eval₂vars (jAtWidth ℂ w hw) u P = 0)
    (g : SL(2,ℤ)) {v : ℕ} (hv : 0 < v) {s : LaurentSeries ℂ} {B : ℂ → ℂ} (bm : MeromorphicAt B 0)
    (bv : ∀ z : ℍ, f (g • z) = B (Periodic.qParam v z))
    (be : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates s q (B q)) :
    LaurentDescent.eval₂vars (jAtWidth ℂ v hv) s P = 0 := by
  obtain ⟨J,jm,jv⟩ := j_parameter hw
  let F (z : ℍ) := evalP P (analyticJ z) (f z)
  have mF (z : ℍ) : MeromorphicAt (F ∘ ofComplex) (z:ℂ) := evalP_mer P
    ((UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt (mer z)
  have vF (z : ℍ) : F z = evalP P (J (Periodic.qParam w z)) (Y (Periodic.qParam w z)) := by simp only [F,jv,val]
  have zF : ∀ z : ℍ, order F z = ⊤ := by
    apply (cusp_zero_iff mF hw (evalP_mer P jm ym) vF).mp
    filter_upwards [evalP_germ hw jv ev P] with q e
    rw [rel] at e
    exact e.unique (by simp)
  obtain ⟨K,km,kv⟩ := j_parameter hv
  have mg (z : ℍ) : MeromorphicAt ((F ∣[(0:ℤ)] g) ∘ ofComplex) (z:ℂ) := by
    have h : MeromorphicAt (F ∘ ofComplex) (meromorphicRootMobius g z) := by simpa only [meromorphicRootMobius,ofComplex_apply] using mF (g • z)
    apply (h.comp_analyticAt (meromorphicRootMobius_analytic g z)).congr
    filter_upwards with q
    simp [SL_slash_apply,meromorphicRootMobius]
  have vg (z : ℍ) : (F ∣[(0:ℤ)] g) z = evalP P (K (Periodic.qParam v z)) (B (Periodic.qParam v z)) := by
    simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one,F]
    rw [analyticJ_invariant,kv,bv]
  have zg := (cusp_zero_iff mg hv (evalP_mer P km bm) vg).mpr (fun z ↦ (slash_order F g z).trans (zF _))
  apply eq_zero_of_zero_germ
  filter_upwards [evalP_germ hv kv be P,zg] with q es zero
  exact zero ▸ es

end OggCES.J0.CongruenceFourier
