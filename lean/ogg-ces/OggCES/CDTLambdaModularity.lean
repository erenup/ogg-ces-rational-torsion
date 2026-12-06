import OggCES.CDTLambdaCoordinate
import OggCES.AnalyticConstancy

/-! The level two transformations of the lambda product. -/

section
noncomputable section
namespace OggCES.J0.CDTLambdaCoordinate
open UpperHalfPlane Function Filter ModularForm
open scoped Topology Manifold MatrixGroups
open ModularGroup

def complementWeights (d : ℕ) : ℤ := if d=1 then 16 else if d=2 then -24 else if d=4 then 8 else 0

def complement (z : ℍ) : ℂ := etaUnitAtZero 4 complementWeights (Periodic.qParam 2 z)

private theorem divs : (4:ℕ).divisors = {1,2,4} := by decide

private theorem small (z : ℍ) : ‖Periodic.qParam 2 z‖ < 1 := by simpa using norm_qParam_lt_one 2 z

private theorem half_param (z : ℍ) : Periodic.qParam 1 ((z:ℂ)/2) = Periodic.qParam 2 (z:ℂ) := by
  unfold Periodic.qParam
  congr 1
  simp
  ring

theorem complement_eta (z : ℍ) : complement z =
    (eta ((z:ℂ)/2))^16 * (eta (2*(z:ℂ)))^8 / (eta z)^24 := by
  let w : ℍ := ⟨(z:ℂ)/2, by simpa using half_pos z.im_pos⟩
  have tot : ∑ d ∈ (4:ℕ).divisors, (d:ℤ)*complementWeights d = 24*(0:ℤ) := by
    rw [divs]; norm_num [complementWeights]
  have eqn := etaProduct_eq_leading_mul_unit 4 complementWeights 0 tot w
  simp only [zpow_zero,one_mul,show Periodic.qParam 1 (w:ℂ) = _ from half_param z] at eqn
  change etaUnitAtZero .. = _
  rw [← eqn]
  unfold etaProduct
  rw [divs]
  have e2 : 2*(w:ℂ) = z := by dsimp [w]; ring
  have e4 : 4*(w:ℂ) = 2*(z:ℂ) := by dsimp [w]; ring
  norm_num [complementWeights,e2,e4,div_eq_mul_inv]
  simp only [w, div_eq_mul_inv, one_mul]
  ring

private theorem eta_transform_eight {w : ℂ} (hw : 0 < w.im) :
    eta (-1/w)^8 = w^4 * (eta w)^8 := by
  have e : eta (-1/w) = (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt w * eta w) := eta_comp_eq_csqrt_I_inv hw
  have sq (z : ℂ) (hz : z ≠ 0) : Complex.sqrt z ^ 8 = z^4 := by
    rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]
    ring_nf
    rw [show Complex.log z * 4 = (4:ℕ) * Complex.log z by ring,Complex.exp_nat_mul,Complex.exp_log hz]
  rw [e,mul_pow,mul_pow, inv_pow,sq _ Complex.I_ne_zero,sq _ (show w ≠ 0 from fun e ↦ by simp [e] at hw),Complex.I_pow_four,inv_one,one_mul]

theorem lambda_S_complement (z : ℍ) : lambda (S • z) = complement z := by
  have h := lambda_eta (S • z)
  rw [div_eq_iff (by norm_num : (16:ℂ) ≠ 0)] at h
  rw [h,complement_eta]
  have h2 : 0 < (2*(z:ℂ)).im := by simpa [Complex.mul_im] using z.im_pos
  have hh : 0 < ((z:ℂ)/2).im := by simpa using half_pos z.im_pos
  simp only [modular_S_smul, inv_neg, div_pow, mul_pow, ←pow_mul, Nat.reduceMul]
  have z0 := z.ne_zero
  have a : (-(z:ℂ)⁻¹)/2 = -1/(2*(z:ℂ)) := by ring
  have b : 2*(-(z:ℂ)⁻¹) = -1/((z:ℂ)/2) := by ring
  have c : (-(z:ℂ)⁻¹) = -1/(z:ℂ) := by ring
  rw [a,b,c, show (16:ℕ)=8*2 by decide, show (24:ℕ)=8*3 by decide,
    pow_mul (eta (-1/((z:ℂ)/2))),pow_mul (eta (-1/(z:ℂ))),eta_transform_eight hh,
    eta_transform_eight z.im_pos,eta_transform_eight h2]
  field_simp [eta_ne_zero z.im_pos]
  ring

theorem complement_S (z : ℍ) : complement (S • z) = lambda z := by
  rw [← lambda_S_complement]
  apply congrArg lambda
  apply UpperHalfPlane.ext
  simp only [modular_S_smul, inv_neg, inv_inv, neg_neg]

private theorem euler_neg {q : ℂ} (hq : ‖q‖ < 1) :
    eulerUnit (-q) = oddUnit q * eulerUnit (q^2) := by
  let f (k : ℕ) := 1 - (-q)^(k+1)
  have ss : Summable fun k : ℕ ↦ ‖-(-q)^(k+1)‖ := by
    simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
  have seq (g : ℕ → ℕ) (hg : Injective g) : Multipliable (fun k ↦ f (g k)) :=
    multipliable_one_add_of_summable (ss.comp_injective hg)
  have eqn := tprod_even_mul_odd (seq (fun k ↦ 2*k) (by intro i j h; dsimp at h; omega))
    (seq (fun k ↦ 2*k+1) (by intro i j h; dsimp at h; omega))
  have odd : oddUnit q = ∏' k, f (2*k) := by
    apply tprod_congr; intro k
    simp [f, pow_succ, pow_mul]
  have ev : eulerUnit (q^2) = ∏' k, f (2*k+1) := by
    apply tprod_congr; intro k
    rw [← pow_mul, show 2*(k+1)=2*k+1+1 by omega]
    simp [f,pow_succ,pow_mul,sub_eq_add_neg]
  rw [odd,ev]
  exact eqn.symm

private theorem duplication {q : ℂ} (hq : ‖q‖ < 1) :
    eulerUnit (-q)*eulerUnit q*eulerUnit (q^4) = eulerUnit (q^2)^3 := by
  have h2 : ‖q^2‖ < 1 := by simpa using pow_lt_one₀ (norm_nonneg _) hq (by decide : (2:ℕ)≠0)
  have a := euler_mul_plus hq
  have b := euler_mul_plus h2
  rw [←pow_mul] at b
  norm_num at b
  rw [euler_neg hq,←b]
  have e := odd_mul_even hq
  linear_combination (norm := ring) (eulerUnit (q^2))^2 * a + (eulerUnit q * (eulerUnit (q^2))^2) * e

private theorem coordinate_eta_terms (q : ℂ) : coordinate q =
    q * eulerUnit q ^ 8 * eulerUnit (q^4)^16 / eulerUnit (q^2)^24 := by
  simp [coordinate,etaUnitAtZero,divs,exponents,div_eq_mul_inv]
  ring

private theorem complement_eta_terms (q : ℂ) : etaUnitAtZero 4 complementWeights q =
    eulerUnit q ^ 16 * eulerUnit (q^4)^8 / eulerUnit (q^2)^24 := by
  simp [etaUnitAtZero,divs,complementWeights,div_eq_mul_inv]
  ring

private theorem T_param (z : ℍ) : Periodic.qParam 2 ((T • z : ℍ):ℂ) = -Periodic.qParam 2 z := by
  simp only [modular_T_smul, coe_vadd,Complex.ofReal_one,Periodic.qParam,Complex.ofReal_ofNat]
  rw [show 2*Real.pi*Complex.I*(1+(z:ℂ))/2 =
    2*Real.pi*Complex.I*(z:ℂ)/2 + Real.pi*Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem T_formulas (z : ℍ) : lambda (T • z) = -lambda z / complement z ∧
    complement (T • z) = 1 / complement z := by
  let q := Periodic.qParam 2 (z:ℂ)
  have hq : ‖q‖ < 1 := small z
  have d := duplication hq
  have n := euler_ne hq
  have n2 : eulerUnit (q^2) ≠ 0 := euler_ne (by simpa using pow_lt_one₀ (norm_nonneg _) hq (by decide : (2:ℕ)≠0))
  have n4 : eulerUnit (q^4) ≠ 0 := euler_ne (by simpa using pow_lt_one₀ (norm_nonneg _) hq (by decide : (4:ℕ)≠0))
  have dn : eulerUnit (-q) = eulerUnit (q^2)^3 / (eulerUnit q * eulerUnit (q^4)) := by
    apply (eq_div_iff (mul_ne_zero n n4)).mpr
    simpa [mul_assoc] using d
  have av (t : ℍ) : lambda t = 16 * coordinate (Periodic.qParam 2 t) := by rw [mul_comm]; exact (div_eq_iff (by norm_num : (16:ℂ) ≠ 0)).mp (lambda_qParam t)
  simp only [av,complement,T_param,coordinate_eta_terms,complement_eta_terms]
  change 16 * (-q * eulerUnit (-q)^8 * eulerUnit ((-q)^4)^16 / eulerUnit ((-q)^2)^24) =
    -(16 * (q * eulerUnit q^8 * eulerUnit (q^4)^16 / eulerUnit (q^2)^24)) /
      (eulerUnit q^16 * eulerUnit (q^4)^8 / eulerUnit (q^2)^24) ∧
    eulerUnit (-q)^16 * eulerUnit ((-q)^4)^8 / eulerUnit ((-q)^2)^24 =
       1 / (eulerUnit q^16 * eulerUnit (q^4)^8 / eulerUnit (q^2)^24)
  rw [neg_sq, show (-q)^4=q^4 by ring, dn]
  constructor <;> field_simp

theorem lambda_ne_zero (z : ℍ) : lambda z ≠ 0 := by
  have h := (div_eq_iff (by norm_num : (16:ℂ) ≠ 0)).mp (lambda_eta z)
  rw [h]
  apply mul_ne_zero _ (by norm_num)
  apply pow_ne_zero
  exact div_ne_zero (mul_ne_zero (eta_ne_zero (by simpa using half_pos z.im_pos))
    (pow_ne_zero _ (eta_ne_zero (by simpa [Complex.mul_im] using z.im_pos)))) (pow_ne_zero _ (eta_ne_zero z.im_pos))

theorem complement_ne_zero (z : ℍ) : complement z ≠ 0 := by rw [← lambda_S_complement]; exact lambda_ne_zero _

theorem holomorphic_lambda : MDiff lambda := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let A (w : ℂ) := 16 * (eta (w/2) * (eta (2*w))^2 / (eta w)^3)^8
  have diff : DifferentiableOn ℂ A {w : ℂ | 0 < w.im} := by
    intro w hw
    change 0 < w.im at hw
    have hh : 0 < (w/2).im := by simpa using half_pos hw
    have hd : 0 < (2*w).im := by simpa [Complex.mul_im] using hw
    have d1 := (differentiableAt_eta_of_mem_upperHalfPlaneSet hh).comp w
      (show DifferentiableAt ℂ (fun t : ℂ ↦ t/2) w by fun_prop)
    have d2 := (differentiableAt_eta_of_mem_upperHalfPlaneSet hd).comp w
      (show DifferentiableAt ℂ (fun t : ℂ ↦ 2*t) w by fun_prop)
    have prod := ((d1.mul (d2.pow 2)).div ((differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow 3) (pow_ne_zero _ (eta_ne_zero hw))).pow 8
    exact ((show DifferentiableAt ℂ (fun _ : ℂ ↦ (16:ℂ)) w by fun_prop).mul prod).differentiableWithinAt
  apply diff.congr
  intro w hw
  have eqn := (div_eq_iff (by norm_num : (16:ℂ) ≠ 0)).mp (lambda_eta ⟨w,hw⟩)
  simpa [A,ofComplex_apply_of_im_pos hw, mul_comm _ (16:ℂ)] using eqn

theorem holomorphic_complement : MDiff complement := by
  have e : complement = fun z : ℍ ↦ lambda (S • z) := funext fun z ↦ (lambda_S_complement z).symm
  rw [e]
  exact holomorphic_lambda.comp (mdifferentiable_smul (g := S)
    (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ S).det:ℝ); simp))

/-- At level one a holomorphic invariant whose limit at infinity is zero vanishes. -/
theorem levelOne_zero {F : ℍ → ℂ} (hol : MDiff F) (s : ∀ z, F (S • z) = F z)
    (t : ∀ z, F (T • z) = F z) (lim : Tendsto F atImInfty (𝓝 0)) : F = 0 := by
  have hs : F ∣[(0:ℤ)] S = F := by ext z; simpa [SL_slash_def] using s z
  have ht : F ∣[(0:ℤ)] T = F := by ext z; simpa [SL_slash_def] using t z
  have inv := SlashInvariantForm.slash_action_generators_SL2Z hs ht
  let M : ModularForm 𝒮ℒ 0 := {
    toFun := F
    slash_action_eq' := by rintro _ ⟨g,rfl⟩; exact inv g
    holo' := hol
    bdd_at_cusps' := by
      intro c hc
      apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
      intro g _
      rw [show F ∣[(0:ℤ)] g = F from inv g]
      exact lim.isBigO_one ℝ }
  obtain ⟨b,eb⟩ := ModularFormClass.levelOne_weight_zero_const M
  change F = Function.const ℍ b at eb
  rw [eb] at lim ⊢
  have : b = 0 := tendsto_nhds_unique tendsto_const_nhds lim
  simp [this]

private def relation (z : ℍ) : ℂ :=
  (lambda z + complement z - 1)^6 / (lambda z ^ 2 * complement z ^ 2)

private theorem relation_liminfty : Tendsto relation atImInfty (𝓝 0) := by
  let a (q : ℂ) := 16*etaUnitAtZero 4 exponents q
  let b := etaUnitAtZero 4 complementWeights
  let d := dslope b 0
  have ha : AnalyticAt ℂ a 0 := analyticAt_const.mul (analyticAt_etaUnitAtZero 4 exponents)
  have hb : AnalyticAt ℂ b 0 := analyticAt_etaUnitAtZero 4 complementWeights
  have hd : AnalyticAt ℂ d 0 := analyticAt_dslope_zero hb
  have a0 : a 0 = 16 := by simp [a]
  have b0 : b 0 = 1 := by simp [b]
  let H (q : ℂ) := q^4 * ((a q + d q)^6 / ((a q)^2*(b q)^2))
  have hH : ContinuousAt H 0 := (continuousAt_id.pow _).mul
    (((ha.continuousAt.add hd.continuousAt).pow _).div ((ha.continuousAt.pow _).mul (hb.continuousAt.pow _))
      (by simp [a0,b0]))
  have H0 : H 0 = 0 := by simp [H]
  have hq : Tendsto (fun z : ℍ ↦ Periodic.qParam 2 z) atImInfty (𝓝 0) :=
    ((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<2)).comp tendsto_coe_atImInfty).mono_right nhdsWithin_le_nhds
  rw [← H0]
  apply (hH.tendsto.comp hq).congr
  intro z
  let q := Periodic.qParam 2 (z:ℂ)
  have nq : q ≠ 0 := Periodic.qParam_ne_zero _
  have av : lambda z = q*a q := by
    rw [(div_eq_iff (by norm_num : (16:ℂ) ≠ 0)).mp (lambda_qParam z)]
    change q * _ * 16 = q * (16 * _)
    ring
  have bv : complement z = b q := rfl
  have db : q * d q = b q - 1 := by simpa [d,b0] using sub_smul_dslope b 0 q
  have nz : a q ≠ 0 := by intro e; apply lambda_ne_zero z; simp [av,e]
  have nb : b q ≠ 0 := complement_ne_zero z
  change H q = relation z
  simp only [H,relation,av,bv]
  rw [show q*a q+b q-1 = q*(a q+d q) by rw [mul_add,db]; ring]
  field_simp

theorem lambda_add_complement (z : ℍ) : lambda z + complement z = 1 := by
  have h : relation = 0 := by
    apply levelOne_zero
    · exact (((holomorphic_lambda.add holomorphic_complement).sub mdifferentiable_const).pow 6).div
        ((holomorphic_lambda.pow 2).mul (holomorphic_complement.pow 2))
        (fun z ↦ mul_ne_zero (pow_ne_zero _ (lambda_ne_zero z)) (pow_ne_zero _ (complement_ne_zero z)))
    · intro t
      simp only [relation,lambda_S_complement,complement_S]
      ring
    · intro t
      simp only [relation,(T_formulas t).1,(T_formulas t).2]
      have n1 := lambda_ne_zero t
      have n2 := complement_ne_zero t
      field_simp
      ring
    · exact relation_liminfty
  have e := congrFun h z
  change _ / _ = 0 at e
  have n : lambda z ^ 2 * complement z ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (lambda_ne_zero z)) (pow_ne_zero _ (complement_ne_zero z))
  exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 6≠0) |>.mp ((div_eq_zero_iff.mp e).resolve_right n))

theorem lambda_S (z : ℍ) : lambda (S • z) = 1-lambda z := by
  rw [lambda_S_complement]
  linear_combination lambda_add_complement z

theorem lambda_T (z : ℍ) : lambda (T • z) = lambda z/(lambda z-1) := by
  rw [(T_formulas z).1,show lambda z-1 = -complement z by linear_combination lambda_add_complement z]
  rw [div_neg,neg_div]

theorem lambda_ne_one (z : ℍ) : lambda z ≠ 1 := by
  intro e
  exact complement_ne_zero z (by linear_combination lambda_add_complement z - e)

end OggCES.J0.CDTLambdaCoordinate
