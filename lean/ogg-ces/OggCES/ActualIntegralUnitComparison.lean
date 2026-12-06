import OggCES.Compat.UpperHalfPlanePeriod

import OggCES.RationalUnitRepresentative

/-! An analytic modular unit with its actual integral Laurent expansion
lifts to the rational Fourier field, with matching normalized p-adic
coefficients and zero divisor on the affine normalization. -/

section
noncomputable section
namespace OggCES.J0.RationalUnit
open UpperHalfPlane Function Filter PowerSeries ModularForm CongruenceSubgroup CongruenceFourier
  FourierDivisor IntegralFourier TraceCongruence
open scoped MatrixGroups Manifold Topology

def integralFraction (b : ℤ) (u : (PowerSeries ℤ)ˣ) : K :=
 (algebraMap _ K (X : PowerSeries ℤ))^b*algebraMap _ K u.val

theorem specialized (b : ℤ) (u : (PowerSeries ℤ)ˣ) :
    specialize ℂ (integralFraction b u) = laurent b 1 (u.val.map (Int.castRingHom ℂ)) := by
  simp [integralFraction,laurent]

theorem cuspPeriod {N : ℕ} (hN : 0<N) {H : ℍ→ℂ}
    (inv : ∀ g∈Gamma0 N, ∀ z : ℍ, H (g • z)=H z) (g : SL(2,ℤ)) :
    Periodic ((fun z : ℍ ↦ H (g • z)) ∘ ofComplex) (gammaZeroCuspWidth N g:ℝ) := by
  let w := gammaZeroCuspWidth N g
  have mem := (cusp_translation_mem_iff N w hN g).2 dvd_rfl
  apply OggCES.Compat.periodic_comp_ofComplex
  intro z
  have he := inv _ mem (g • z)
  change H (g • ((w:ℝ) +ᵥ z))=_
  rw [show (w:ℝ)=((w:ℤ):ℝ) by simp,← modular_T_zpow_smul]
  simpa only [mul_smul,inv_smul_smul] using he

private theorem modular {N : ℕ} (hn : 0<N) {H : ℍ→ℂ} (hol : MDiff H)
    (inv : ∀ g∈Gamma0 N, ∀ z : ℍ, H (g • z)=H z) (cusp : ∀g, MeromorphicAt (cuspGerm N H g) 0) :
    IsCongruenceMeromorphicFunction H := by
  refine ⟨⟨N,hn,fun g hg ↦ funext fun z ↦ by simpa [SL_slash_apply] using inv g (CongruenceSubgroup.Gamma0_mem.mpr (CongruenceSubgroup.Gamma_mem.mp hg).2.2.1) z⟩,
    fun z ↦ ((UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt,?_⟩
  intro g
  let w := gammaZeroCuspWidth N g
  have pos : 0<w := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hn)
  refine ⟨w,pos,?_⟩
  have fix : H ∣[(0:ℤ)] g=fun z ↦ H (g • z) := by funext z; simp [SL_slash_apply]
  rw [fix]
  exact meromorphicInParameter_of_cuspFunction pos (cuspPeriod hn inv g) (cusp g)

private theorem cuspRep {H : ℍ→ℂ} (per : Periodic (H ∘ ofComplex) (1:ℝ)) (b : ℤ) (u : (PowerSeries ℤ)ˣ)
    (h₁ : constantCoeff u.val=1)
    (an : AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z/(Periodic.qParam 1 z)^b)) 0)
    (exp : qExpansion 1 (fun z : ℍ ↦ H z/(Periodic.qParam 1 z)^b)=u.val.map (Int.castRingHom ℂ)) :
    Represents 1 H (specialize ℂ (integralFraction b u)) := by
  let U := cuspFunction 1 (fun z : ℍ ↦ H z/(Periodic.qParam 1 z)^b)
  have tay : taylorAtZero U = u.val.map (Int.castRingHom ℂ) := by
    rw [← exp]
    ext i
    simp [U,taylorAtZero,qExpansion_coeff]
  have value : U 0=1 := by
    have z := congrArg (coeff 0) tay
    simpa [taylorAtZero,coeff_zero_eq_constantCoeff_apply,h₁] using z
  refine ⟨cuspFunction 1 H,U,b,1,fun z ↦ by simpa using (eq_cuspFunction z one_ne_zero per).symm,an,value,?_,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)]
      with q nq small
    have neq : q≠0 := nq
    have im := Periodic.im_invQParam_pos_of_norm_lt_one (h:=1) one_pos (by simpa [Metric.mem_ball, dist_zero_right] using small) neq
    have qp : Periodic.qParam 1 (ofComplex (Periodic.invQParam 1 q))=q := by
      simpa [ofComplex_apply_of_im_pos im] using Periodic.qParam_right_inv (h:=1) one_ne_zero neq
    simp only [U,cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ neq,comp_apply,qp,mul_one]
    field_simp [zpow_ne_zero b neq]
  · intro i
    rw [tay,coeff_map,one_mul,Int.coe_castRingHom]
    exact isAlgebraic_intCast _
  · rw [specialized,tay]

theorem lift {N : ℕ} (hn : 0<N) {H : ℍ→ℂ} (b : ℤ) (u : (PowerSeries ℤ)ˣ)
    (hol : MDiff H) (inv : ∀ g∈Gamma0 N, ∀ z : ℍ, H (g • z)=H z)
    (cusps : ∀g, MeromorphicAt (cuspGerm N H g) 0) (h₁ : constantCoeff u.val=1)
    (an : AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z/(Periodic.qParam 1 z)^b)) 0)
    (exp : qExpansion 1 (fun z : ℍ ↦ H z/(Periodic.qParam 1 z)^b)=u.val.map (Int.castRingHom ℂ)) :
    ∃ f : Functions N, RepresentsUnit f H ∧ f.toMul.val.val=integralFraction b u := by
  have per : Periodic (H ∘ ofComplex) (1:ℝ) := by
    simpa [gammaZeroCuspWidth,hn.ne'] using cuspPeriod hn inv 1
  let i : TowerGenerator := ⟨1,H,modular hn hol inv cusps,specialize ℂ (integralFraction b u),cuspRep per b u h₁ an exp⟩
  have eqn : i.value.val = laurentAt one_pos (JFourier.asLaurent ℂ (integralFraction b u)) :=
    (laurentAt_classical one_pos _).symm
  obtain ⟨x,hx⟩ := (gammaZero_rational_fixed hn i.value).mp ⟨slash_fixed inv,fun σ ↦ by
    rw [eqn,laurentAt_galois,← FourierBaseChange.coefficients_asLaurent,FourierGalois.act_rational]⟩
  have eqval : x.val=integralFraction b u := by
    apply (JFourier.asLaurent ℂ).injective
    apply (laurentAt one_pos).injective
    exact (rationalFixedEmbedding_val N x).symm.trans ((congrArg Subtype.val hx).trans eqn)
  have nx : x≠0 := by
    intro h
    have hz : integralFraction b u=0 := eqval.symm.trans (congrArg Subtype.val h)
    exact (mul_ne_zero (zpow_ne_zero b ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero))
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr u.ne_zero)) hz
  exact ⟨Additive.ofMul (Units.mk0 x nx),⟨i,rfl,hx.symm⟩,eqval⟩

private theorem expansion_of_representative {N : ℕ} {f : Functions N} {H : ℍ→ℂ}
    (rep : RepresentsUnit f H) (per : Periodic (H ∘ ofComplex) (1:ℝ))
    (b : ℤ) (u : (PowerSeries ℤ)ˣ) (h₁ : constantCoeff u.val=1)
    (an : AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z/(Periodic.qParam 1 z)^b)) 0)
    (exp : qExpansion 1 (fun z : ℍ ↦ H z/(Periodic.qParam 1 z)^b)=u.val.map (Int.castRingHom ℂ)) :
    f.toMul.val.val=integralFraction b u := by
  obtain ⟨i,hi,he⟩ := rep
  let j : TowerGenerator := ⟨1,H,hi ▸ i.modular,specialize ℂ (integralFraction b u),cuspRep per b u h₁ an exp⟩
  have eqn : j.value.val = laurentAt one_pos (JFourier.asLaurent ℂ (integralFraction b u)) :=
    (laurentAt_classical one_pos _).symm
  apply (JFourier.asLaurent ℂ).injective
  apply (laurentAt one_pos).injective
  exact (rationalFixedEmbedding_val N f.toMul.val).symm.trans <|
    ((congrArg Subtype.val he.symm).trans (congrArg Subtype.val (generator_value_eq_of_eq (j:=j) hi))).trans eqn

private theorem unitPart_of_integralFraction (ℓ : ℕ) [Fact ℓ.Prime] {N : ℕ} {f : Functions N}
    (b : ℤ) (u : (PowerSeries ℤ)ˣ) (h₁ : constantCoeff u.val=1) (e : f.toMul.val.val=integralFraction b u) :
    (Weierstrass.unitPart ((padic ℓ) (fourier N f)).toMul).val = u.val.map (Int.castRingHom ℤ_[ℓ]) := by
  apply Weierstrass.unitPart_of_laurent b u h₁
  refine ⟨1,1,one_ne_zero,one_ne_zero,?_⟩
  rw [div_self',one_mul]
  apply Units.ext
  change specialize ℤ_[ℓ] f.toMul.val.val = _
  rw [e]
  simp [integralFraction,Weierstrass.parameter,Weierstrass.seriesUnit]

/-- The arithmetic comparison needed to realize the integral eta modular units,
using the actual open divisor of the normal modular function field. -/
def comparison (ℓ : ℕ) [Fact ℓ.Prime] {N : ℕ} (hn : 0<N) :
    LargePrime.AnalyticComparison ℓ N (openDivisor hn.ne') (PadicDisc.rationalFourierPattern ℓ N) where
  represents f H := RepresentsUnit f H ∧ Periodic (H ∘ ofComplex) (1:ℝ)
  rationalLift H b u hol _ inv cs h1 an exp := by
    obtain ⟨f,hf,_⟩ := lift hn b u hol inv cs h1 an exp
    exact ⟨f,hf,by simpa [gammaZeroCuspWidth,hn.ne'] using cuspPeriod hn inv 1⟩
  open_divisor _ _ rep hol nv := open_divisor_eq_zero hn rep.1 hol nv
  integral_expansion _ _ rep b u h1 an exp n _ := by
    have eqn := expansion_of_representative rep.1 rep.2 b u h1 an exp
    change EulerRoot.pattern ℓ _ n = _
    exact congrArg (fun U ↦ EulerRoot.pattern ℓ U n) (unitPart_of_integralFraction ℓ b u h1 eqn)

theorem realize_eta_pattern {N ℓ : ℕ} [Fact ℓ.Prime] (hn : 0<N) (large : 5≤ℓ)
    (ε : ℕ → ZMod ℓ) (hε : ε N=0) :
    ∃ f : Functions N, openDivisor hn.ne' f = 0 ∧
      ∀ n>0, PadicDisc.rationalFourierPattern ℓ N f n=ε (n.gcd N) :=
  (comparison ℓ hn).realize hn Fact.out large ε hε

end OggCES.J0.RationalUnit
