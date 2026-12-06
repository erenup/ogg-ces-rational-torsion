import OggCES.ActualRationalFourierComparison
import OggCES.CDTCommonCusp

/-! Every actual rational unit of the normalized affine modular curve has a
holomorphic, nowhere vanishing representative on the upper half-plane. -/

section
noncomputable section
namespace OggCES.J0.RationalUnit
open UpperHalfPlane Function Filter PowerSeries ModularForm CongruenceSubgroup CongruenceFourier
  FourierDivisor IntegralFourier TraceCongruence LaurentEvaluation ComplexFourier GlobalTate FourierBaseChange
  Polynomial
open scoped MatrixGroups Manifold Topology Polynomial
attribute [local instance] FourierBaseChange.planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg
  GlobalTate.scalarTower GlobalTate.finiteField GlobalTate.separable

theorem presentation {N : ℕ} (hn : 0<N) (f : Functions N) :
    ∃ A B : ℂ[X][X], polySeries hn B ≠ 0 ∧
      JFourier.asLaurent ℂ f.toMul.val.val=polySeries hn A / polySeries hn B ∧
      ∀ z : ℍ, (interiorGerm z (rationalFixedEmbedding N f.toMul.val).val).val =
        (↑((evaluateOnGammaZero hn A / evaluateOnGammaZero hn B) ∘ ofComplex) :
          Germ (𝓝[≠] (z:ℂ)) ℂ) := by
  let ext := FourierGalois.rationalInclusion ℂ N hn.ne' (FourierDivisor.function hn.ne' f.toMul.val)
  let := plane_fractionField ℂ N hn.ne'
  obtain ⟨a,b,hb,frac⟩ := IsFractionRing.div_surjective (plane ℂ N hn.ne') ext
  obtain ⟨A,rfl⟩ := polynomial_surjective hn a
  obtain ⟨B,rfl⟩ := polynomial_surjective hn b
  have nz := mem_nonZeroDivisors_iff_ne_zero.mp hb
  refine ⟨A,B,fun h ↦ nz (Subtype.ext ((polynomial_val hn B).trans h)),?_,?_⟩
  · have e := congrArg Subtype.val frac.symm
    change coefficients ℂ (JFourier.asLaurent ℚ f.toMul.val.val) = (polynomial hn A).val / (polynomial hn B).val at e
    simpa only [coefficients_asLaurent,polynomial_val] using e
  · intro z
    rw [interiorGerm_rational]
    change (realization hn z ext).val = _
    rw [← frac,map_div₀,realization_regular,realization_regular]
    have nzG := (map_ne_zero_iff _ (planeGerm_injective hn z)).mpr nz
    let get (P : ℂ[X][X]) := evaluateOnGammaZero hn P ∘ ofComplex
    have reg (P : ℂ[X][X]) : planeFunction hn (polynomial hn P) = evaluateOnGammaZero hn P :=
      (planeFunction_polynomial hn P)
    have mer (P : ℂ[X][X]) := ((UpperHalfPlane.mdifferentiable_iff.mp (evaluateOnGammaZero_holomorphic hn P)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt
    let den := planeGerm hn z (polynomial hn B)
    have nev : ∀ᶠ w in 𝓝[≠] (z:ℂ), get B w≠0 := by
      apply (mer B).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      intro zero
      apply nzG
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      change (planeFunction hn (polynomial hn B) ∘ ofComplex : ℂ→ℂ) =ᶠ[𝓝[≠] (z:ℂ)] 0
      rw [reg]; exact zero
    let q := DiscCenter.germOf (z:ℂ) (get A / get B) ((mer A).div (mer B))
    suffices planeGerm hn z (polynomial hn A) / den = q by exact congrArg Subtype.val this
    apply (div_eq_iff nzG).mpr
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [nev] with w nw
    change planeFunction hn _ (ofComplex w) = get A w / get B w * planeFunction hn _ (ofComplex w)
    simpa only [reg,get,Function.comp_apply] using (div_mul_cancel₀ (get A w) nw).symm

private theorem plane_analytic {N : ℕ} (hn : 0<N) (P : ℂ[X][X]) (z : ℍ) :
    AnalyticAt ℂ (evaluateOnGammaZero hn P ∘ ofComplex) (z:ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp (evaluateOnGammaZero_holomorphic hn P)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem normalized_plane {N : ℕ} (hn : 0<N) (f : Functions N)
    (hf : openDivisor hn.ne' f=0) (A B : ℂ[X][X])
    (realizes : ∀ z : ℍ, (interiorGerm z (rationalFixedEmbedding N f.toMul.val).val).val =
        (↑((evaluateOnGammaZero hn A / evaluateOnGammaZero hn B) ∘ ofComplex) :
          Germ (𝓝[≠] (z:ℂ)) ℂ)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0<z.im} ∧ (∀ z : ℍ, H z≠0) ∧
      (∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (evaluateOnGammaZero hn A / evaluateOnGammaZero hn B) ∘ ofComplex) ∧
      (∀ g∈Gamma0 N, ∀ z : ℍ, H (g • z : ℍ)=H z) := by
  let F := (evaluateOnGammaZero hn A / evaluateOnGammaZero hn B) ∘ ofComplex
  have mer : MeromorphicOn F {z | 0<z.im} := fun z hz ↦
    (plane_analytic hn A ⟨z,hz⟩).meromorphicAt.div (plane_analytic hn B ⟨z,hz⟩).meromorphicAt
  have rep (z : ℍ) : rationalRealization hn z (FourierDivisor.function hn.ne' f.toMul.val) =
      DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos) := by
    exact (interiorGerm_rational hn z f.toMul.val).symm.trans (Subtype.ext (realizes z))
  have divi : OrdersDivisible hn.ne' f.toMul.val 0 := by
    intro v
    simp [← openDivisor_apply, hf]
  have ord (z : ℍ) : meromorphicOrderAt F (z:ℂ)=0 := by
    obtain ⟨nt,dv⟩ := order_of_representative hn f.toMul.val (fun e ↦ f.toMul.ne_zero (Subtype.ext e)) F mer rep 0 divi z
    rw [← WithTop.coe_untop₀_of_ne_top nt]
    simpa using (zero_dvd_iff.mp (show (0:ℤ) ∣ _ from dv))
  let H := toMeromorphicNFOn F {z | 0<z.im}
  have normal := meromorphicNFOn_toMeromorphicNFOn F {z | 0<z.im}
  have agree (z : ℍ) : H =ᶠ[𝓝[≠] (z:ℂ)] F := mer.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos
  have horder (z : ℍ) : meromorphicOrderAt H (z:ℂ)=0 := (meromorphicOrderAt_congr (agree _)).trans (ord z)
  refine ⟨H,(fun z hz ↦ (normal hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (le_of_eq (horder ⟨z,hz⟩).symm)),fun z ↦ (normal z.im_pos).meromorphicOrderAt_eq_zero_iff.mp (horder z),agree,?_⟩
  intro g hg
  apply meromorphicRoot_invariant_of_germs normal g
  intro z
  filter_upwards [(meromorphicRootMobius_punctured g z).eventually (agree (g • z)),agree z,
    mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t l r pos
  change H (meromorphicRootMobius g t) = H t
  rw [l,r]
  simp only [F,Function.comp_apply,Pi.div_apply,evaluateOnGammaZero,meromorphicRootMobius,ofComplex_apply,
    analyticJ_invariant,analyticJ_dilate_invariant hn hg]

theorem eval_ratio {N : ℕ} (hn : 0<N) (A B : ℂ[X][X]) :
    ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates (polySeries hn A / polySeries hn B) q
      ((evaluateOnGammaZero hn A / evaluateOnGammaZero hn B) (invPoint q)) := by
  have near (P : ℂ[X][X]) : CuspEval (polySeries hn P) (evaluateOnGammaZero hn P ∘ invPoint) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq small
    simpa only [Function.comp_apply,param_invPoint nq (by simpa [Metric.mem_ball,dist_zero_right] using small)]
      using eval_poly hn P (invPoint q)
  filter_upwards [near A,eval_inv (polynomial_cusp_meromorphic hn B) (near B),self_mem_nhdsWithin] with q ea eb nq
  simpa only [div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply,Function.comp_apply] using ea.mul (show q≠0 from nq) eb

private theorem repaired_cusp {h w : ℕ} (hh : 0<h) (hw : 0<w) {H F : ℍ→ℂ}
    (hol : MDiff H) (per : Periodic (H ∘ ofComplex) (h:ℝ)) (par : MeromorphicInParameter w F)
    (germs : ∀ z : ℍ, H ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] F ∘ ofComplex) :
    MeromorphicAt (cuspFunction h H) 0 := by
  have pos := Nat.mul_pos hw hh
  obtain ⟨A,ma,va⟩ := par.of_dvd pos (dvd_mul_right w h)
  have big := meromorphicInParameter_of_germs hol pos
    (show Periodic (H ∘ ofComplex) ((w*h:ℕ):ℝ) by simpa using per.nat_mul w) ma (fun z ↦ ?_)
  · exact OggCES.CDT.cusp_regular_at_period hh pos hol per big
  · filter_upwards [germs z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t eqv ht
    rw [eqv,Function.comp_apply,va (ofComplex t)]
    simp [ofComplex_apply_of_im_pos ht]

/-- Every affine rational modular unit has its actual normalized analytic
representative. It is holomorphic and nowhere zero on the upper half-plane
and meromorphic at the least cusp width of every cusp. -/
theorem open_unit_value {N : ℕ} (hn : 0<N) (f : Functions N) (hf : openDivisor hn.ne' f=0) :
    ∃ H : ℍ→ℂ, RepresentsFourier f H ∧ MDiff H ∧ (∀ z, H z≠0) ∧
      (∀ g∈Gamma0 N, ∀ z : ℍ, H (g • z)=H z) ∧
      ∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm N H g) 0 := by
  obtain ⟨A,B,nb,form,repr⟩ := presentation hn f
  obtain ⟨E,hE,nv,agree,inv⟩ := normalized_plane hn f hf A B repr
  let H := fun z : ℍ ↦ E z
  let F := evaluateOnGammaZero hn A / evaluateOnGammaZero hn B
  have hol : MDiff H := fun z ↦ (hE _ z.im_pos).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z)
  have restrict (z : ℍ) : H ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] E := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t ht
    simp [H,ofComplex_apply_of_im_pos ht]
  have same (z : ℍ) : H ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] F ∘ ofComplex := (restrict z).trans (agree z)
  refine ⟨H,⟨fun z ↦ (repr z).trans (Germ.coe_eq.mpr (same z).symm),?_⟩,hol,nv,inv,?_⟩
  · filter_upwards [eval_ratio hn A B,PadicDisc.near_poly_ne hn B nb] with q eval bq
    let z := invPoint q
    have nz : (evaluateOnGammaZero hn B ∘ ofComplex) (z:ℂ) ≠ 0 := by simpa [z] using bq
    have aF : AnalyticAt ℂ (F ∘ ofComplex) (z:ℂ) := (plane_analytic hn A z).div (plane_analytic hn B z) nz
    have eqv := (((hE _ z.im_pos).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds aF.meromorphicNFAt).mp
      (agree z)).eq_of_nhds
    rw [form]
    have samev : H (invPoint q)=F (invPoint q) := by simpa only [Function.comp_apply,ofComplex_apply,H,z] using eqv
    rw [samev]; exact eval
  · intro g
    let w := gammaZeroCuspWidth N g
    have pos : 0<w := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hn)
    have cla := (plane_radicands_modular (r:=1) hn one_pos A B).1.2.2 g
    obtain ⟨d,hd,par⟩ := cla
    have sameG : ∀ z : ℍ, (fun v : ℍ ↦ H (g • v)) ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)]
        (fun v : ℍ ↦ F (g • v)) ∘ ofComplex := fun z ↦ by
      filter_upwards [(meromorphicRootMobius_punctured g z).eventually (same (g • z))] with t e
      simpa only [Function.comp_apply,meromorphicRootMobius,ofComplex_apply] using e
    have hg : MDiff (fun v : ℍ ↦ H (g • v)) := by
      have action : MDiff (H ∣[(0:ℤ)] g) := hol.slash (0:ℤ) (g : GL (Fin 2) ℝ)
      simpa only [SL_slash_def,neg_zero,zpow_zero,mul_one] using action
    apply repaired_cusp pos hd hg (cuspPeriod hn inv g) (F:=fun z : ℍ ↦ F (g • z)) _ sameG
    simpa only [SL_slash_def,neg_zero,zpow_zero,mul_one] using par

end OggCES.J0.RationalUnit
