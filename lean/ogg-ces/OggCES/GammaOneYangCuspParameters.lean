import OggCES.GammaOneYangEulerFactors
import OggCES.PlaneFractionModularity
import OggCES.CDTCommonCusp
import OggCES.JFourierBridge

/-! # Meromorphic parameters for Siegel functions at all cusps -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J0 OggCES.J1 UpperHalfPlane Function Filter TraceCongruence ComplexFourier
open P2MW.S_ModularCurve_SiegelUnit_exists_isIntegral_hasSum_siegelFun.ModularCurve.SiegelUnit.SEXP1
open scoped MatrixGroups Topology

private def seriesValue (N g : ℕ) (s : ℤ) (q : ℂ) :=
  ∑' k : ℕ, coef N g s k*q^k

private theorem seriesValue_analytic (N g : ℕ) (s : ℤ) : AnalyticAt ℂ (seriesValue N g s) 0 := by
  let c := PowerSeries.mk (coef N g s)
  apply (JFourier.hasFPowerSeriesOnBall_of_disk_sum (c:=c) ?_).hasFPowerSeriesAt.analyticAt
  intro q hq
  have H := EulerProdFam.hasSum_coeff_W (Pc_coeff_zero N g (zeta N s) (zeta N s)⁻¹)
    M2_coeff_zero (Pc_dom N g (norm_zeta N s).le (norm_zeta_inv N s).le) hq
  have conv := H.summable.mul_left (if g=0 then 1-zeta N s else 1)
  simpa only [c,PowerSeries.coeff_mk,seriesValue,coef,mul_assoc] using conv.hasSum

private theorem seriesValue_zero (N g : ℕ) (s : ℤ) :
    seriesValue N g s 0 = if g=0 then 1-zeta N s else 1 := by
  rw [seriesValue,tsum_eq_single 0 (fun n hn ↦ by simp [hn]),pow_zero,mul_one,coef,
    EulerProdFam.coeff_W (Pc_coeff_zero N g (zeta N s) (zeta N s)⁻¹) (le_refl 0),EulerProdFam.pp_zero]
  simp

/-- In the parameter of width 12N² the Bernoulli numerator is the leading
exponent whenever the characteristic is nontrivial. The constant coefficient
of the remaining analytic factor is given for every characteristic. -/
theorem siegel_reduced_leading_parameter {N : ℕ} (hn : 0 < N) (g : ℕ) (hg : g < N) (s : ℤ) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧
      V 0 = -Complex.exp (Real.pi*Complex.I*(s:ℂ)*((g:ℂ)-(N:ℂ))/(N:ℂ)^2) *
        (if g=0 then 1-zeta N s else 1) ∧
      ∀ z : ℍ, ModularCurve.siegelFun N g s (z:ℂ) =
        (Periodic.qParam ((N*(12*N) : ℕ) : ℝ) z)^bernoulliNumerator N g *
          V (Periodic.qParam ((N*(12*N) : ℕ) : ℝ) z) := by
  let w := N*(12*N)
  let a := bernoulliNumerator N g
  let C := -Complex.exp (Real.pi*Complex.I*(s:ℂ)*((g:ℂ)-(N:ℂ))/(N:ℂ)^2)
  let U := seriesValue N g s
  have pos : 0 < 12*N := by omega
  have hU : AnalyticAt ℂ U ((0:ℂ)^(12*N)) := by
    simpa only [zero_pow pos.ne'] using seriesValue_analytic N g s
  refine ⟨fun q : ℂ ↦ C*U (q^(12*N)),
    analyticAt_const.mul (hU.comp (f:=fun q : ℂ ↦ q^(12*N)) (analyticAt_id.pow _)),
    by simp only [zero_pow pos.ne',U,seriesValue_zero,C],fun z ↦ ?_⟩
  change ModularCurve.siegelFun N (g:ℤ) s (z:ℂ) =
    (Periodic.qParam w z)^a * (C * U ((Periodic.qParam w z)^(12*N)))
  rw [← mul_assoc ((Periodic.qParam w z)^a) C,mul_comm ((Periodic.qParam w z)^a) C]
  have qp : (Periodic.qParam w z)^(12*N) = ArchSkel.qN N z := by
    rw [ArchSkel.qN_eq_qParam]
    exact CDT.qParam_power_at_width hn pos z
  have lead : (Periodic.qParam w z)^a =
      Complex.exp (2*Real.pi*Complex.I*(6*(g:ℂ)^2-6*(g:ℂ)*(N:ℂ)+(N:ℂ)^2)*(z:ℂ)/(12*(N:ℂ)^2)) := by
    rw [Periodic.qParam,← Complex.exp_int_mul]
    congr 1
    dsimp only [w,a,bernoulliNumerator]
    push_cast
    field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast hn.ne']
  have eqn := (hasSum_coef N hn g hg s z).tsum_eq.symm
  simp only [Int.cast_natCast] at eqn
  change ModularCurve.siegelFun N (g:ℤ) s (z:ℂ) = C*(Periodic.qParam w z)^a*U ((Periodic.qParam w z)^(12*N))
  rw [qp,lead]
  have nc : C ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  exact ((div_eq_iff (mul_ne_zero nc (Complex.exp_ne_zero _))).mp eqn).trans (mul_comm _ _)

/-- A reduced Siegel factor has a meromorphic germ in the width 12N² parameter. -/
theorem siegel_parameter_reduced {N : ℕ} (hn : 0 < N) (g : ℕ) (hg : g < N) (s : ℤ) :
    MeromorphicInParameter (N*(12*N)) (fun z : ℍ ↦ ModularCurve.siegelFun N g s (z:ℂ)) := by
  obtain ⟨U,an,_,eqn⟩ := siegel_reduced_leading_parameter hn g hg s
  exact ⟨fun q ↦ q^bernoulliNumerator N g*U q,
    (analyticAt_id.meromorphicAt.zpow _).mul an.meromorphicAt,eqn⟩

open P2MW.S_ModularCurve_SiegelUnit_prod_siegelFun_pow_specialLinearGroup_smul.SiegelTransport in
/-- Reducing an arbitrary first characteristic preserves the meromorphic parameter. -/
theorem siegel_parameter (N : ℕ) [NeZero N] (r s : ℤ) :
    MeromorphicInParameter (N*(12*N)) (fun z : ℍ ↦ ModularCurve.siegelFun N r s (z:ℂ)) := by
  let g := (r % (N:ℤ)).toNat
  have np : (0:ℤ)<N := by exact_mod_cast NeZero.pos N
  have ge : (g:ℤ)=r % (N:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ np.ne')
  have gn : g < N := by
    exact_mod_cast ge.trans_lt (Int.emod_lt_of_pos _ np)
  have shift : (g:ℤ)+(r/(N:ℤ))*(N:ℤ)=r := by rw [ge,Int.emod_add_ediv_mul]
  obtain ⟨F,hF,vals⟩ := siegel_parameter_reduced (NeZero.pos N) g gn s
  refine ⟨fun q ↦ (dR N s)^(r/(N:ℤ))*F q,(MeromorphicAt.const _ _).mul hF,fun z ↦ ?_⟩
  have eqn := siegelFun_add_int_mul_fst N (g:ℤ) s z (r/(N:ℤ))
  rw [shift] at eqn
  exact eqn.trans (congrArg (fun t : ℂ ↦ (dR N s)^(r/(N:ℤ))*t) (vals z))

/-- The actual dilated factor has a meromorphic germ at every cusp. -/
theorem factor_at_all_cusps (N : ℕ) [NeZero N] (g : ℕ) : AtAllCusps (factor N (NeZero.pos N) g) := by
  let f := fun z : ℍ ↦ -ModularCurve.siegelFun N (g:ℤ) 0 (z:ℂ)
  have cusps : AtAllCusps f := by
    intro γ
    obtain ⟨μ,_,action⟩ := ModularCurve.siegelFun_specialLinearGroup_smul N γ
    obtain ⟨F,hol,rep⟩ := siegel_parameter N ((g:ℤ)*γ 0 0+0*γ 1 0) ((g:ℤ)*γ 0 1+0*γ 1 1)
    refine ⟨N*(12*N),Nat.mul_pos (NeZero.pos N) (Nat.mul_pos (by decide : 0<12) (NeZero.pos N)),
      fun q ↦ -(μ*F q),((MeromorphicAt.const μ 0).mul hol).neg,fun z ↦ ?_⟩
    change -ModularCurve.siegelFun N (g:ℤ) 0 (γ • z:ℍ) = _
    exact congrArg (fun v : ℂ ↦ -v) ((action (g:ℤ) 0 z).trans
      (congrArg (fun v : ℂ ↦ μ*v) (rep z)))
  exact cusps.dilate (NeZero.pos N)

end OggCES.J1.Yang
