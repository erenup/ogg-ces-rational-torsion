import OggCES.CDTOddRadicalAllWeights
import OggCES.CDTAnalyticDegree
import OggCES.OrdinaryTowerRoot

/-! The untreated ordinary root of the rational Fourier field is in the
congruence tower assuming only the elementary abelian two-vertex assertion.
This also identifies the power of that very root in the tower. -/

section
noncomputable section
namespace OggCES.J0.PadicDisc
open CDT.WeakFields Filter Function PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceFourier CongruenceSubgroup
open scoped Topology Manifold MatrixGroups NumberField Polynomial
set_option maxHeartbeats 2200000

theorem radical_integer_all_weights {ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (ihara : RadicalIhara ℓ) (k : ℤ) :
    RadicalCDTAt ℓ k := by
  apply radicalCDTAt_all_weights _ k
  apply radicalCDTAt_zero
  intro n hn a
  exact congruence_of_odd_radical large hn CDT.Schwarz.global_disk ihara a

def radicalClearingCriterion (n : ℕ) (integer : ∀ k, RadicalCDTAt n k) : IntegralClearingCriterion where
  allows k f := f^n∈congruence ((n:ℤ)*k)
  scale {k f} c hf := by
    have eqn : (c • f)^n = c^n • f^n := by funext z; simp [Pi.smul_apply,smul_eq_mul,mul_pow]
    exact eqn ▸ (congruence _).smul_mem _ hf
  delta {k f} m hf := by
    rw [mul_pow,mul_add]
    exact mul_congruence (power_congruence (⟨1,one_pos,fun g _ ↦ delta_slash m g⟩ :
      discriminant^m ∈ congruence ((m:ℤ)*12)) n) hf
  criterion Γ fi k := integer k Γ fi

theorem CuspRoot.power_congruent {n : ℕ} (hn : 0<n) {F : ℂ → ℂ}
    (R : CuspRoot n F) (base : (fun z : ℍ ↦ F z) ∈ congruence 0) :
    (fun z : ℍ ↦ R.root z)^n ∈ congruence 0 := by
  obtain ⟨M,hM,fix⟩ := base
  refine ⟨M,hM,fun g hg ↦ ?_⟩
  have inv (z : ℍ) : F ((g • z : ℍ):ℂ) = F z := by
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using congrFun (fix g hg) z
  obtain ⟨c,hc,trans⟩ := meromorphicRoot_transform_scalar hn R.normal R.power g inv
  funext z
  simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one,Pi.pow_apply,trans z,mul_pow,hc,one_mul]

theorem clearing_power_of_germs {n : ℕ} {k : ℤ} {r d h : ℍ → ℂ}
    (power : r^n∈congruence 0) (dc : d∈congruence k) (hol : MDiff h)
    (prod : ∀ z : ℍ, h ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*(r ∘ ofComplex)) :
    h^n∈congruence ((n:ℤ)*k) := by
  have germs (z : ℍ) : (h^n) ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)]
      ((d^n) ∘ ofComplex)*((r^n) ∘ ofComplex) := by
    filter_upwards [prod z] with u eqn
    simpa only [comp_apply,Pi.pow_apply,Pi.mul_apply,mul_pow]
      using congrArg (·^n) eqn
  obtain ⟨M,hM,fix⟩ := power
  obtain ⟨m,hm,dfix⟩ := power_congruence dc n
  refine ⟨m*M,Nat.mul_pos hm hM,fun g hg ↦ ?_⟩
  let z : ℍ := ⟨Complex.I,by simp⟩
  apply HeckeBranches.analytic_unique z ((hol.pow n).slash _ (g : GL (Fin 2) ℝ)) (hol.pow n)
  have eqn := slash_product_germ (k:=(n:ℤ)*k) germs g z
  rw [dfix g (gamma_anti (dvd_mul_right _ _) hg),fix g (gamma_anti (dvd_mul_left _ _) hg)] at eqn
  exact eqn.trans (germs z).symm

theorem CuspRoot.clearing_power_congruent {n : ℕ} (hn : 0<n) {F : ℂ → ℂ}
    (R : CuspRoot n F) (base : (fun z : ℍ ↦ F z) ∈ congruence 0)
    {k : ℤ} {d h : ℍ → ℂ} (dc : d∈congruence k) (hol : MDiff h)
    (prod : ∀ z : ℍ, h ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*R.root) :
    h^n∈congruence ((n:ℤ)*k) := by
  apply clearing_power_of_germs (R.power_congruent hn base) dc hol
  intro z
  filter_upwards [prod z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u eqn up
  simpa only [comp_apply,Pi.mul_apply,ofComplex_apply_of_im_pos up] using eqn

theorem ordinary_tower_root_of_radicalIhara {N ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ)
    (ihara : RadicalIhara ℓ) (hn : 0<N) (a : IntegralFourier.jField N) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' a ℓ)
    (zero : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a nz)) = 0) :
    ∃ y : tower, y^ℓ = (rationalFixedEmbedding N a).val := by
  let pos := (Fact.out : ℓ.Prime).pos
  obtain ⟨G,hG⟩ := exists_rational_expansion a.val nz
  obtain ⟨F,mer,atPoint,root,other,A,B,b,c,U,nc,hu,u₀,series,repr,cusp⟩ :=
    roots_and_rational_cusp hn a nz G hG ℓ 1 pos divisor
  have plain : (fun z : ℍ ↦ F z) = evaluateOnGammaZero hn A / evaluateOnGammaZero hn B := funext repr
  have base := plain ▸ (ComplexFourier.plane_radicands_modular hn one_pos A B).1
  obtain ⟨z,pt,_⟩ := regular_points hn one_pos repr nc hu u₀ cusp
  obtain ⟨R⟩ := root_with_width pos root base ⟨z,pt⟩
  obtain ⟨S,t,d,V,s₀,sp,nd,da,hv,v₀,rv,tv⟩ := plain_cusp_series hn G hG.1 R nc hu u₀ series repr cusp
  let crit := radicalClearingCriterion ℓ (radical_integer_all_weights large ihara)
  obtain ⟨modular,x,_,rep,_,_⟩ := single_equation_at_cusp_of_criterion crit hn a nz divisor zero G hG mer atPoint R other
    S s₀ sp t d nd da V hv v₀ rv tv (fun P H hol prod ↦ by
      let d := PoleClearing.clearingForm P
      have fix : (d : ℍ→ℂ) ∈ congruence ((P.natDegree:ℤ)*12) :=
        ⟨1,one_pos,fun g _ ↦ d.slash_action_eq' _ (by simp)⟩
      apply R.clearing_power_congruent pos base.1 fix
        (fun w ↦ (hol w w.im_pos).differentiableAt.mdifferentiableAt.comp w (mdifferentiable_coe w))
      intro w
      filter_upwards [prod w,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos)] with u e hu
      simpa only [comp_apply,ofComplex_apply_of_im_pos hu] using e)
  let i : TowerGenerator := ⟨⟨R.width,R.width_pos⟩,_,modular,x.val,rep⟩
  exact ⟨i.value,R.exact_power hn a z (mer _ z.im_pos) (atPoint z) modular x.val rep⟩

end OggCES.J0.PadicDisc
