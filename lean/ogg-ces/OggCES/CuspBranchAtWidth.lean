import OggCES.RationalCuspGerm
import OggCES.BoundedGermCDT

/-! Exact cusp units of the ordinary plane quotient and its rational translation
in a common positive cusp width. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries Filter Function UpperHalfPlane ModularForm LaurentEvaluation
open scoped Polynomial NumberField Topology

private theorem pow_punctured {w : ℕ} (hw : w ≠ 0) :
    Tendsto (fun q : ℂ ↦ q^w) (𝓝[≠] 0) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · conv_rhs => rw [← zero_pow hw (M₀ := ℂ)]
    exact (continuousAt_id.pow w : ContinuousAt (fun q : ℂ ↦ q^w) 0).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact pow_ne_zero _ hq

theorem phase_punctured {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun q : ℂ ↦ c*q) (𝓝[≠] 0) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · conv_rhs => rw [← mul_zero c]
    exact (continuousAt_const.mul continuousAt_id : ContinuousAt (fun q : ℂ ↦ c*q) 0).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact mul_ne_zero hc hq

theorem taylor_at_power {U : ℂ → ℂ} (hu : AnalyticAt ℂ U 0) {w : ℕ} (hw : w ≠ 0) :
    taylorAtZero (fun q : ℂ ↦ U (q^w)) = expand w hw (taylorAtZero U) := by
  have h' : AnalyticAt ℂ U ((fun q : ℂ ↦ q^w) 0) := by simpa [hw] using hu
  apply taylor_of_eventual_sum (h'.comp (f := fun q : ℂ ↦ q^w) (analyticAt_id.pow w))
  filter_upwards [(pow_punctured hw).eventually (taylor_eval hu)] with q hs
  have inj : Injective (w*·) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hw) h
  apply (inj.hasSum_iff (fun n hn ↦ ?_)).mp
  · change HasSum (fun m : ℕ ↦ (expand w hw (taylorAtZero U)).coeff (w*m) * q^(w*m)) _
    simpa only [coeff_expand_mul,pow_mul,comp_apply] using hs
  · rw [coeff_expand_of_not_dvd _ _ _ (fun ⟨m,e⟩ ↦ hn ⟨m,e.symm⟩),zero_mul]

theorem taylor_at_phase {U : ℂ → ℂ} (hu : AnalyticAt ℂ U 0) {c : ℂ} (hc : c ≠ 0) :
    taylorAtZero (fun q : ℂ ↦ U (c*q)) = rescale c (taylorAtZero U) := by
  have h' : AnalyticAt ℂ U ((fun q : ℂ ↦ c*q) 0) := by simpa using hu
  apply taylor_of_eventual_sum (h'.comp (f := fun q : ℂ ↦ c*q) (analyticAt_const.mul analyticAt_id))
  filter_upwards [(phase_punctured hc).eventually (taylor_eval hu)] with q e
  simpa only [comp_apply,coeff_rescale,mul_pow,mul_assoc,mul_left_comm] using e

theorem taylor_at_phase_quotient {K : Type*} [Field K] [NumberField K]
    (ι : K →ₐ[ℚ] ℂ) {ζ : K} (nz : ι ζ ≠ 0) {G : PowerSeries K} (g₀ : constantCoeff G = 1)
    {U : ℂ → ℂ} (hu : AnalyticAt ℂ U 0) (u₀ : U 0 = 1) (hG : taylorAtZero U = map ι.toRingHom G) :
    taylorAtZero (fun q ↦ U (ι ζ * q) / U q) = map ι.toRingHom (translatedUnit ζ G g₀) := by
  let V := fun q ↦ U (ι ζ * q) / U q
  have ha : AnalyticAt ℂ (fun q ↦ U (ι ζ*q)) 0 :=
    (show AnalyticAt ℂ U (ι ζ*0) by rwa [mul_zero]).comp (analyticAt_const.mul analyticAt_id)
  have hv : AnalyticAt ℂ V 0 := ha.div hu (u₀ ▸ one_ne_zero)
  have identity : V*U =ᶠ[𝓝 0] fun q ↦ U (ι ζ*q) := by
    filter_upwards [hu.continuousAt.eventually_ne (u₀ ▸ one_ne_zero)] with q nq
    exact div_mul_cancel₀ _ nq
  have eqn := taylorAtZero_congr identity
  rw [taylorAtZero_mul hv hu,taylor_at_phase hu nz,hG] at eqn
  apply mul_right_cancel₀ (b := map ι.toRingHom G)
  · exact (map_ne_zero_iff _ (PowerSeries.map_injective _ ι.injective)).mpr (fun h ↦ by simp [h] at g₀)
  · rw [← map_mul,(translatedUnit_spec ζ G g₀).2,← rescale_map]; exact eqn

private theorem eval_same_q {N : ℕ} (hn : 0 < N) (P : ℂ[X][X]) {z v : ℍ}
    (same : Periodic.qParam 1 z = Periodic.qParam 1 v) :
    evaluateOnGammaZero hn P z = evaluateOnGammaZero hn P v := by
  have e := eval_poly hn P z
  rw [same] at e
  exact HasSum.unique e (eval_poly hn P v)

private theorem eval_invPoint {N : ℕ} (hn : 0 < N) {F : ℂ → ℂ} {A B : ℂ[X][X]}
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    {z : ℍ} :
    F z = F (Periodic.invQParam 1 (Periodic.qParam 1 z)) := by
  let q := Periodic.qParam 1 z
  have nq := Periodic.qParam_ne_zero (z:ℂ) (h := 1)
  have sq := Periodic.norm_qParam_lt_one one_pos z.im_pos
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one one_pos sq nq
  let v := invPoint q
  have eqn : Periodic.qParam 1 z = Periodic.qParam 1 v := (param_invPoint nq sq).symm
  change F z = F (Periodic.invQParam 1 q)
  rw [← show (v:ℂ) = Periodic.invQParam 1 q from congrArg (fun z : ℍ ↦ (z:ℂ)) (ofComplex_apply_of_im_pos pos),repr,repr,
    eval_same_q hn A eqn,eval_same_q hn B eqn]

private theorem width_equal {w : ℕ} (hw : 0 < w) {q : ℂ} (nq : q ≠ 0) (sq : ‖q‖ < 1) :
    let z := ofComplex (Periodic.invQParam w q)
    Periodic.qParam 1 z = q^w ∧ ((z:ℂ) = Periodic.invQParam w q) := by
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one (by exact_mod_cast hw : 0 < (w:ℝ)) sq nq
  have co : (ofComplex (Periodic.invQParam w q) : ℂ) = Periodic.invQParam w q :=
    congrArg (fun z : ℍ ↦ (z:ℂ)) (ofComplex_apply_of_im_pos pos)
  refine ⟨?_,co⟩
  rw [co]
  have ee := Periodic.qParam_right_inv (by exact_mod_cast hw.ne' : (w:ℝ) ≠ 0) nq
  conv_rhs => rw [← ee]
  simp only [Periodic.qParam, ← Complex.exp_nat_mul,Complex.ofReal_natCast,Complex.ofReal_one,div_one]
  congr 1
  have nn : (w:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  field_simp

/-- The root and its translate use the same ordinary cusp coordinate. In width
w the ordinary exponent is multiplied by w, while the quotient has order zero
and leading coefficient the indicated root of unity. -/
theorem plane_cusp_at_width {N : ℕ} (hn : 0 < N) {F U : ℂ → ℂ} {A B : ℂ[X][X]} {b : ℤ} {c : ℚ}
    (nc : c ≠ 0) (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    (cusp : (fun q ↦ F (Periodic.invQParam 1 q)) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q)
    {w r : ℕ} (hw : 0 < w) (hr : 0 < r) :
    (cuspFunction w (fun z : ℍ ↦ F z) =ᶠ[𝓝[≠] 0] fun q ↦ q^((w:ℤ)*b) * (c:ℂ) * U (q^w)) ∧
    (cuspFunction w (fun z : ℍ ↦ LargePrime.quotientOfTranslate r F z) =ᶠ[𝓝[≠] 0]
      fun q ↦ RationalTranslation.phase r ^ b * (U (RationalTranslation.phase r * q^w) / U (q^w))) := by
  let ζ := RationalTranslation.phase r
  have nz : ζ ≠ 0 := (RationalTranslation.phase_primitive hr).ne_zero hr.ne'
  have orig := (pow_punctured hw.ne').eventually cusp
  have shifted := ((phase_punctured nz).comp (pow_punctured hw.ne')).eventually cusp
  have sp : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖q‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds (by simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) one_pos)
  constructor <;> filter_upwards [self_mem_nhdsWithin,sp,orig,shifted] with q nq sq eqn trans
  all_goals
    let z := ofComplex (Periodic.invQParam w q)
    obtain ⟨qw,_⟩ := width_equal hw nq sq
    have val : F z = (q^w)^b*(c:ℂ)*U (q^w) := (eval_invPoint hn repr).trans (qw ▸ eqn)
  · change Periodic.cuspFunction (w:ℝ) (fun t : ℂ ↦ F (ofComplex t)) q = _
    rw [Periodic.cuspFunction_eq_of_nonzero _ _ nq,zpow_mul,zpow_natCast]
    exact val
  · let t : ℝ := (r:ℝ)⁻¹
    have qtr : Periodic.qParam 1 (t +ᵥ z : ℍ) = ζ * q^w := by
      rw [← qw]
      simp only [t,ζ,RationalTranslation.phase,coe_vadd,Periodic.qParam,Complex.ofReal_one,div_one,mul_add,Complex.exp_add]
      rfl
    have sh : F ((t+ᵥz:ℍ):ℂ) = (ζ*q^w)^b * (c:ℂ) * U (ζ*q^w) := by
      rw [eval_invPoint hn repr,qtr]; exact trans
    change Periodic.cuspFunction (w:ℝ) (fun u : ℂ ↦ LargePrime.quotientOfTranslate r F (ofComplex u)) q = _
    rw [Periodic.cuspFunction_eq_of_nonzero _ _ nq]
    change F ((z:ℂ)+(r:ℂ)⁻¹) / F z = _
    have co : ((t+ᵥz:ℍ):ℂ) = (z:ℂ)+(r:ℂ)⁻¹ := by simp [coe_vadd,t,add_comm]
    rw [← co,sh,val,mul_zpow]
    have n0 := zpow_ne_zero b (pow_ne_zero w nq)
    have n1 : (c:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr nc
    by_cases h : U (q^w) = 0
    · simp [h]
    · field_simp; rfl

private theorem plane_analytic {N : ℕ} (hn : 0 < N) {F : ℂ → ℂ} {A B : ℂ[X][X]}
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    {z : ℍ} (bn : evaluateOnGammaZero hn B z ≠ 0) : AnalyticAt ℂ F (z:ℂ) := by
  let V (P : ℂ[X][X]) := evaluateOnGammaZero hn P ∘ ofComplex
  have analytic (P : ℂ[X][X]) : AnalyticAt ℂ (V P) (z:ℂ) := (UpperHalfPlane.mdifferentiable_iff.mp
    (evaluateOnGammaZero_holomorphic hn P)).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  apply ((analytic A).div (analytic B) (show V B (z:ℂ) ≠ 0 by simpa [V] using bn)).congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with x hx
  simpa [V,ofComplex_apply_of_im_pos hx] using (repr ⟨x,hx⟩).symm

private theorem regular_at_point {N r : ℕ} (hn : 0 < N) {F : ℂ → ℂ} {A B : ℂ[X][X]}
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    (z : ℍ) (ha : evaluateOnGammaZero hn A z ≠ 0) (hb : evaluateOnGammaZero hn B z ≠ 0)
    (ht : evaluateOnGammaZero hn B ((r : ℝ)⁻¹ +ᵥ z) ≠ 0) :
    AnalyticAt ℂ F (z : ℂ) ∧ AnalyticAt ℂ (LargePrime.quotientOfTranslate r F) (z : ℂ) := by
  have den : AnalyticAt ℂ F (z : ℂ) := plane_analytic (A := A) (B := B) hn repr hb
  have num : AnalyticAt ℂ F (((r : ℝ)⁻¹ +ᵥ z : ℍ) : ℂ) :=
    plane_analytic (A := A) (B := B) hn repr ht
  have shift : (((r : ℝ)⁻¹ +ᵥ z : ℍ) : ℂ) = (z : ℂ) + (r : ℂ)⁻¹ := by
    simp [coe_vadd, add_comm]
  rw [shift] at num
  have nz : F z ≠ 0 := by rw [repr z]; exact div_ne_zero ha hb
  have trans : AnalyticAt ℂ (fun y : ℂ ↦ y + (r : ℂ)⁻¹) (z : ℂ) :=
    analyticAt_id.add analyticAt_const
  exact ⟨den, (num.comp (f := fun y : ℂ ↦ y + (r : ℂ)⁻¹) trans).div den nz⟩

set_option maxHeartbeats 800000 in
/-- Even a representation using totalized division is holomorphic at all
points sufficiently far up the cusp, as are its rational translates. -/
theorem regular_near_width {N : ℕ} (hn : 0 < N) {F : ℂ → ℂ} {A B : ℂ[X][X]} {w r : ℕ}
    (hw : 0 < w) (hr : 0 < r) (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    (an : polySeries hn A ≠ 0) (bn : polySeries hn B ≠ 0) :
    ∀ᶠ q in 𝓝[≠] (0:ℂ), let z := ofComplex (Periodic.invQParam w q)
      AnalyticAt ℂ F (z:ℂ) ∧ AnalyticAt ℂ (LargePrime.quotientOfTranslate r F) (z:ℂ) := by
  let ζ := RationalTranslation.phase r
  have nz : ζ ≠ 0 := (RationalTranslation.phase_primitive hr).ne_zero hr.ne'
  have p (P : ℂ[X][X]) {q : ℂ} (nq : q ≠ 0) (sq : ‖q‖ < 1) (v : ℍ) (eqn : Periodic.qParam 1 v = q) :
      evaluateOnGammaZero hn P v = evaluateOnGammaZero hn P (invPoint q) :=
    eval_same_q hn P (eqn.trans (param_invPoint nq sq).symm)
  have sp : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖q‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds (by simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) one_pos)
  filter_upwards [self_mem_nhdsWithin,sp,(pow_punctured hw.ne').eventually (near_poly_ne hn A an),
    (pow_punctured hw.ne').eventually (near_poly_ne hn B bn),
    ((phase_punctured nz).comp (pow_punctured hw.ne')).eventually (near_poly_ne hn B bn)]
    with q nq sq a b br
  let z := ofComplex (Periodic.invQParam w q)
  let t : ℝ := (r:ℝ)⁻¹
  have qw : Periodic.qParam 1 z = q^w := (width_equal hw nq sq).1
  have qtr : Periodic.qParam 1 (t +ᵥ z : ℍ) = ζ * q^w := by
    rw [← qw]
    simp only [t,ζ,RationalTranslation.phase,coe_vadd,Periodic.qParam,Complex.ofReal_one,div_one,mul_add,Complex.exp_add]
  have bound (v : ℍ) {u : ℂ} (eqn : Periodic.qParam 1 v = u) : ‖u‖ < 1 :=
    eqn ▸ Periodic.norm_qParam_lt_one one_pos v.im_pos
  have ea := p A (pow_ne_zero w nq) (bound z qw) z qw
  have eb := p B (pow_ne_zero w nq) (bound z qw) z qw
  have et := p B (mul_ne_zero nz (pow_ne_zero w nq)) (bound _ qtr) _ qtr
  apply regular_at_point (r := r) hn repr z
  · rw [ea]
    exact a
  · rw [eb]
    exact b
  · rw [show (r : ℝ)⁻¹ +ᵥ z = t +ᵥ z from rfl, et]
    exact br


theorem cusp_pow_of_regular {F R Y : ℂ → ℂ} {n w : ℕ} (hw : 0 < w)
    (nr : MeromorphicNFOn R {z | 0 < z.im}) (pow : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z:ℂ)] F)
    (period : ∀ z : ℍ, R z = Y (Periodic.qParam w z))
    (reg : ∀ᶠ q in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F (ofComplex (Periodic.invQParam w q) : ℂ)) :
    Y^n =ᶠ[𝓝[≠] 0] cuspFunction w (fun z : ℍ ↦ F z) := by
  have nrp : MeromorphicNFOn (R^n) {z | 0 < z.im} := by simpa only [zpow_natCast] using nr.zpow (n := (n:ℤ))
  have sp : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖q‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds (by simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) one_pos)
  filter_upwards [self_mem_nhdsWithin,sp,reg] with q nq sq hf
  let z := ofComplex (Periodic.invQParam w q)
  have co := (width_equal hw nq sq).2
  have qw : Periodic.qParam w z = q := by rw [show (z:ℂ) = _ from co]; exact Periodic.qParam_right_inv (by exact_mod_cast hw.ne') nq
  have eqn := (((nrp z.im_pos).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hf.meromorphicNFAt).mp (pow z)).eq_of_nhds
  change Y q^n = Periodic.cuspFunction (w:ℝ) (fun u : ℂ ↦ F (ofComplex u)) q
  rw [Periodic.cuspFunction_eq_of_nonzero _ _ nq]
  have py : R z = Y q := (period z).trans (congrArg Y qw)
  rw [← py]
  exact eqn

theorem plane_nonzero {N : ℕ} (hn : 0 < N) {F U : ℂ → ℂ} {A B : ℂ[X][X]}
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    {b : ℤ} {c : ℚ} (nc : c ≠ 0) (hu : AnalyticAt ℂ U 0) (u₀ : U 0 = 1)
    (cusp : (fun q ↦ F (Periodic.invQParam 1 q)) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q) :
    polySeries hn A ≠ 0 ∧ polySeries hn B ≠ 0 := by
  have nonzero : ∃ z : ℍ, F z ≠ 0 := by
    have sp : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖q‖ < 1 :=
      mem_nhdsWithin_of_mem_nhds (by simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) one_pos)
    have nh : ∀ᶠ q in 𝓝[≠] (0:ℂ), q ≠ 0 := self_mem_nhdsWithin
    obtain ⟨q,hq,small,eqn,neq⟩ := (nh.and (sp.and (cusp.and
      ((hu.continuousAt.eventually_ne (u₀ ▸ one_ne_zero)).filter_mono nhdsWithin_le_nhds)))).exists
    let z := invPoint q
    have co : (z:ℂ) = Periodic.invQParam 1 q := congrArg (fun z : ℍ ↦ (z:ℂ))
      (ofComplex_apply_of_im_pos (Periodic.im_invQParam_pos_of_norm_lt_one one_pos small hq))
    refine ⟨z,?_⟩
    rw [co,show F (Periodic.invQParam 1 q) = q^b * (c:ℂ) * U q from eqn]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq) (Rat.cast_ne_zero.mpr nc)) neq
  obtain ⟨z,nz⟩ := nonzero
  have zero (P : ℂ[X][X]) (eqn : polySeries hn P = 0) : evaluateOnGammaZero hn P z = 0 := by
    have e := eval_poly hn P z
    rw [eqn] at e
    exact HasSum.unique e (by simp)
  exact ⟨fun h ↦ nz (by rw [repr,zero A h,zero_div]),fun h ↦ nz (by rw [repr,zero B h,div_zero])⟩

/-- Once an ordinary upper-half-plane radical is expressed in any cusp
parameter, its genuine cleared coefficients have a common number-field
denominator, using only the zero pattern. -/
theorem bounded_plane_root {N ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < N) (x : IntegralFourier.jField N)
    (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    {G : PowerSeries ℚ} (hG : RationalExpansion x.val G)
    (pattern : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0)
    (P₀ : ℤ[X]) (p₀ : P₀ ≠ 0) {F U : ℂ → ℂ} {A B : ℂ[X][X]} {b : ℤ} {c : ℚ} (nc : c ≠ 0)
    (hu : AnalyticAt ℂ U 0) (u₀ : U 0 = 1) (series : taylorAtZero U = map (Rat.castHom ℂ) G)
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    (cusp : (fun q ↦ F (Periodic.invQParam 1 q)) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q)
    {R Y : ℂ → ℂ} (nr : MeromorphicNFOn R {z | 0 < z.im}) (pow : ∀ z : ℍ, R^ℓ =ᶠ[𝓝[≠] (z:ℂ)] F)
    {w : ℕ} (hw : 0 < w) (mer : MeromorphicAt Y 0) (period : ∀ z : ℍ, R z = Y (Periodic.qParam w z)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P₀ ∣ P ∧ BoundedGerm Y ℓ ((w:ℤ)*b) (c:ℂ)
      (expand w hw.ne' (map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P))) := by
  obtain ⟨an,bn⟩ := plane_nonzero hn repr nc hu u₀ cusp
  have reg := (regular_near_width hn hw (r := 1) one_pos repr an bn).mono (fun _ h ↦ h.1)
  have eqn := (cusp_pow_of_regular hw nr pow period reg).trans (plane_cusp_at_width hn nc repr cusp hw (r := 1) one_pos).1
  let ι := Algebra.ofId ℚ ℂ
  apply bounded_single_germ (K := ℚ) ι hn.ne' x nx divisor P₀ p₀ G hG pattern hw.ne' mer
    (hu.comp_of_eq (f := fun q : ℂ ↦ q^w) (analyticAt_id.pow w) (by simp [hw.ne'])) (by simp [hw.ne',u₀])
    ((w:ℤ)*b) c nc _ eqn
  change PowerSeries.map ι.toRingHom _ = taylorAtZero (fun q : ℂ ↦ U (q^w))
  rw [taylor_at_power hu hw.ne',series,map_expand]
  congr 1

/-- The translated root uses a coefficient field containing the actual phase.
Its leading coefficient is the b-th power of the primitive r-th root of unity. -/
theorem bounded_plane_quotient {N ℓ r : ℕ} [Fact ℓ.Prime] (hn : 0 < N) (x : IntegralFourier.jField N)
    (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    {G : PowerSeries ℚ} (hG : RationalExpansion x.val G) (hr : 0 < r)
    (supported : ∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0)
    (P₀ : ℤ[X]) (p₀ : P₀ ≠ 0) {F U : ℂ → ℂ} {A B : ℂ[X][X]} {b : ℤ} {c : ℚ} (nc : c ≠ 0)
    (hu : AnalyticAt ℂ U 0) (u₀ : U 0 = 1) (series : taylorAtZero U = map (Rat.castHom ℂ) G)
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    (cusp : (fun q ↦ F (Periodic.invQParam 1 q)) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q)
    {R Y : ℂ → ℂ} (nr : MeromorphicNFOn R {z | 0 < z.im})
    (pow : ∀ z : ℍ, R^ℓ =ᶠ[𝓝[≠] (z:ℂ)] LargePrime.quotientOfTranslate r F)
    {w : ℕ} (hw : 0 < w) (mer : MeromorphicAt Y 0) (period : ∀ z : ℍ, R z = Y (Periodic.qParam w z)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P₀ ∣ P ∧
      let S := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
      BoundedGerm Y ℓ 0 (RationalTranslation.phase r ^ b) (expand w hw.ne' (S * rescale (RationalTranslation.phase r) S)) := by
  obtain ⟨an,bn⟩ := plane_nonzero hn repr nc hu u₀ cusp
  have reg := (regular_near_width hn hw hr repr an bn).mono (fun _ h ↦ h.2)
  have eqn := (cusp_pow_of_regular hw nr pow period reg).trans (plane_cusp_at_width hn nc repr cusp hw hr).2
  let z := RationalTranslation.phase r
  have nz : z ≠ 0 := (RationalTranslation.phase_primitive hr).ne_zero hr.ne'
  obtain ⟨E,finite,_,ζ,hz⟩ := exists_phase_field 0 isAlgebraic_zero hr
  let _ : NumberField E := NumberField.mk
  let ι := E.val
  let a : E := (ζ:E)^b
  have lead : ι a = z^b := by rw [show ι a = ι (ζ:E)^b from map_zpow₀ ι _ _,hz]
  have ne : a ≠ 0 := fun h ↦ zpow_ne_zero b nz (lead ▸ h ▸ map_zero ι)
  let V := fun q ↦ U (z*q) / U q
  have tr : AnalyticAt ℂ (fun q : ℂ ↦ U (z*q)) 0 :=
    (show AnalyticAt ℂ U (z*0) by rwa [mul_zero]).comp (f := fun y : ℂ ↦ z*y) (analyticAt_const.mul analyticAt_id)
  have av : AnalyticAt ℂ V 0 := tr.div hu (u₀ ▸ one_ne_zero)
  let D := fun q : ℂ ↦ V (q^w)
  have hD : AnalyticAt ℂ D 0 := av.comp_of_eq (f := fun q : ℂ ↦ q^w) (analyticAt_id.pow w) (by simp [hw.ne'])
  have d₀ : D 0 = 1 := by simp [D,V,hw.ne',u₀]
  have rad : Y^ℓ =ᶠ[𝓝[≠] 0] fun q ↦ q^(0:ℤ) * ι a * D q := by simpa only [zpow_zero,one_mul,lead,D,V,z] using eqn
  rw [← lead]
  apply bounded_translated_germ ι hn.ne' x nx divisor P₀ p₀ G hG hr.ne' ζ hz supported hw.ne' mer hD d₀ 0 a ne _ rad
  have base : taylorAtZero U = map ι.toRingHom (map (Rat.castHom E) G) := by rw [series]; ext i; simp
  change map ι.toRingHom (expand w hw.ne' _) = taylorAtZero (fun q ↦ V (q^w))
  rw [map_expand,taylor_at_power av hw.ne']
  congr 1
  have res := taylor_at_phase_quotient ι (ζ := (ζ:E)) (show ι (ζ:E) ≠ 0 from hz ▸ nz)
    (show constantCoeff (map (Rat.castHom E) G) = 1 from show Rat.castHom E (constantCoeff G) = 1 by rw [hG.1,map_one]) hu u₀ base
  exact res.symm.trans (congrArg
    (fun t : ℂ ↦ taylorAtZero (fun q : ℂ ↦ U (t*q) / U q))
    (show ι (ζ : E) = z from hz))

end OggCES.J0.PadicDisc
