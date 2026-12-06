import OggCES.RationalCuspOrderOrbit
import OggCES.OpenUnitAnalyticValue
import OggCES.CDTOrbitDenominators

/-! The analytic order at each cusp equals its least cusp width times the
rational Puiseux order. The actual rational modular-unit comparison and
Euler-pattern shape need no curve-presentation hypotheses. -/

section
noncomputable section
namespace OggCES.J0.RationalUnit
open UpperHalfPlane Function Filter PowerSeries ModularForm CongruenceSubgroup CongruenceFourier
  FourierDivisor IntegralFourier TraceCongruence LaurentEvaluation OggCES.CDT.WeakFields
open scoped MatrixGroups Manifold Topology
set_option maxHeartbeats 2000000

private theorem pack_order {w : ℕ} (hw : 0<w) (b : ℤ) (S : PowerSeries ℂ)
    (hs : S.coeff 0≠0) : (laurentAt hw (PadicDisc.pack b S)).order=(b:ℚ)/w := by
  let Z := laurentAt hw (PadicDisc.pack b S)
  have lead : Z.coeff ((b:ℚ)/w)≠0 := by
    rw [show Z=_ from rfl,laurentAt_coeff_at]
    simpa [PadicDisc.pack,HahnSeries.coeff_single_mul,PowerSeries.coeff_coe] using hs
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero lead) ?_
  by_contra! lt
  have nz : Z.coeff Z.order≠0 := mt HahnSeries.coeff_order_eq_zero.mp
    (HahnSeries.ne_zero_of_coeff_ne_zero lead)
  apply nz
  by_cases indexed : ∃ i : ℤ, (i:ℚ)/w=Z.order
  · obtain ⟨i,hi⟩ := indexed
    rw [← hi,show Z=_ from rfl,laurentAt_coeff_at]
    change Z.order < (b:ℚ)/w at lt
    rw [← hi,div_lt_div_iff_of_pos_right (by exact_mod_cast hw)] at lt
    have ib : i < b := by exact_mod_cast lt
    simp [PadicDisc.pack,HahnSeries.coeff_single_mul,PowerSeries.coeff_coe,show i-b < 0 by omega]
  · exact laurentAt_coeff_off hw _ (by simpa using indexed)

/-- The meromorphic order at an arbitrary positive Fourier width agrees with
the leading exponent of its embedded, nonzero representing Laurent series. -/
theorem order_comparison {w : ℕ} (hw : 0<w) {H : ℍ→ℂ} {v : Laurent}
    (rep : Represents w H v) (nz : v≠0) (mer : MeromorphicAt (cuspFunction w H) 0) :
    ∃ t : ℤ, meromorphicOrderAt (cuspFunction w H) 0=t ∧ (embedAt hw v).order=(t:ℚ)/w := by
  obtain ⟨Y,U,t,c,values,an,at0,fac,_,rfl⟩ := rep
  have cn : c≠0 := by rintro rfl; simp [laurent] at nz
  have hr : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hrp : (0:ℝ)<w := by exact_mod_cast hw
  have eq : cuspFunction w H =ᶠ[𝓝[≠] (0:ℂ)] Y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq small
    have neq : q≠0 := nq
    have im := Periodic.im_invQParam_pos_of_norm_lt_one (h:=(w:ℝ)) hrp (by simpa [Metric.mem_ball,dist_zero_right] using small) neq
    rw [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ neq]
    change H (ofComplex (Periodic.invQParam w q))=_
    rw [values,ofComplex_apply_of_im_pos im,Periodic.qParam_right_inv hr neq]
  refine ⟨t,(meromorphicOrderAt_eq_int_iff mer).mpr ⟨fun q ↦ c*U q,analyticAt_const.mul an,by simp [at0,cn],?_⟩,?_⟩
  · filter_upwards [eq.trans fac] with q h
    simpa [mul_assoc,smul_eq_mul] using h
  · rw [← laurentAt_classical,classicalLaurent_germ]
    apply pack_order
    simpa [coeff_C_mul,taylorAtZero,at0] using cn

theorem generator_of_modular {N : ℕ} {f : Functions N} {H : ℍ → ℂ}
    (rep : RepresentsFourier f H) (modH : IsCongruenceMeromorphicFunction H)
    (per : Periodic (H ∘ ofComplex) (1:ℝ)) (mer : MeromorphicAt (cuspFunction 1 H) 0) :
    ∃ i : TowerGenerator, i.f=H ∧ i.value=(rationalFixedEmbedding N f.toMul.val).val := by
  have val (z : ℍ) : H z=cuspFunction 1 H (Periodic.qParam (1:ℕ) z) := by simpa using (eq_cuspFunction z one_ne_zero per).symm
  have alg (j : ℤ) : IsAlgebraic ℚ ((JFourier.asLaurent ℂ f.toMul.val.val).coeff j) := by
    rw [← FourierBaseChange.coefficients_asLaurent,FourierBaseChange.coefficients_apply]
    exact isAlgebraic_algebraMap _
  have ev : CuspEval (JFourier.asLaurent ℂ f.toMul.val.val) (cuspFunction 1 H) := by
    filter_upwards [rep.atCusp,self_mem_nhdsWithin] with q h nq
    simpa only [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ (show q≠0 from nq),invPoint,Function.comp_apply] using h
  obtain ⟨v,hv⟩ := represents_of_arithmetic_laurent one_pos (meromorphicInParameter_of_cuspFunction one_pos (by simpa using per) (by simpa using mer)) val ev alg
  let i : TowerGenerator := ⟨1,H,modH,v,hv⟩
  refine ⟨i,rfl,?_⟩
  let z : ℍ := ⟨Complex.I,by simp⟩
  apply (interiorGerm z).injective
  apply Subtype.ext
  rw [interiorGerm_generator,rep.interior]
  rfl

private theorem as_generator {N : ℕ} (hn : 0<N) {f : Functions N} {H : ℍ → ℂ}
    (rep : RepresentsFourier f H) (hol : MDiff H)
    (inv : ∀ g∈Gamma0 N, ∀ z : ℍ, H (g • z)=H z)
    (cusps : ∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm N H g) 0) :
    ∃ i : TowerGenerator, i.f=H ∧ i.value=(rationalFixedEmbedding N f.toMul.val).val := by
  have per : Periodic (H ∘ ofComplex) (1:ℝ) := by
    simpa [gammaZeroCuspWidth,hn.ne'] using cuspPeriod hn inv 1
  have mer : MeromorphicAt (cuspFunction 1 H) 0 := by simpa [cuspGerm,gammaZeroCuspWidth,hn.ne'] using cusps 1
  have modH : IsCongruenceMeromorphicFunction H := by
    refine ⟨⟨N,hn,fun g hg ↦ funext fun z ↦ by simpa [SL_slash_apply] using inv g (CongruenceSubgroup.Gamma0_mem.mpr (CongruenceSubgroup.Gamma_mem.mp hg).2.2.1) z⟩,
      fun z ↦ ((UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt,?_⟩
    intro g
    let w := gammaZeroCuspWidth N g
    have pos : 0<w := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hn)
    refine ⟨w,pos,?_⟩
    simpa only [SL_slash_def,neg_zero,zpow_zero,mul_one] using meromorphicInParameter_of_cuspFunction pos (cuspPeriod hn inv g) (cusps g)
  exact generator_of_modular rep modH per mer

theorem order_at_width {N w : ℕ} {f : Functions N} {H : ℍ → ℂ} {i : TowerGenerator}
    (fi : i.f=H) (ei : i.value=(rationalFixedEmbedding N f.toMul.val).val)
    (g : SL(2,ℤ)) (hw : 0<w) (mer : MeromorphicAt (cuspFunction w (fun z : ℍ ↦ H (g • z))) 0)
    (per : Periodic ((fun z : ℍ ↦ H (g • z)) ∘ ofComplex) (w:ℝ)) :
    ∃ t : ℤ, meromorphicOrderAt (cuspFunction w (fun z : ℍ ↦ H (g • z))) 0=t ∧ cuspOrder f.toMul.val g=(t:ℚ)/w := by
  have slash : i.f ∣[(0:ℤ)] g = fun z : ℍ ↦ H (g • z) := by rw [fi]; simp [SL_slash_def]
  have par : MeromorphicInParameter w (i.f ∣[(0:ℤ)] g) := by
    rw [slash]
    exact meromorphicInParameter_of_cuspFunction hw per mer
  obtain ⟨v,hv⟩ := meromorphic_slash_representative i.modular i.width.property i.represents g hw par
  let j : TowerGenerator := ⟨⟨w,hw⟩,i.f ∣[(0:ℤ)] g,congruence_slash i.modular g,v.val,hv⟩
  have e : j.value=modularSlash g (rationalFixedEmbedding N f.toMul.val).val := by
    rw [← ei,modularSlash_value]
    exact generator_value_eq_of_eq rfl
  have nz : v.val≠0 := by
    have non := (map_ne_zero (modularSlash g)).mpr (show (rationalFixedEmbedding N f.toMul.val).val≠0 from
      fun h ↦ f.toMul.ne_zero ((rationalFixedEmbedding N).injective ((Subtype.ext h : rationalFixedEmbedding N f.toMul.val=0).trans (map_zero _).symm)))
    intro z; apply non; rw [← e]; apply Subtype.ext
    change embedAt hw v.val=0
    rw [z,map_zero]
  rw [slash] at hv
  obtain ⟨t,h,e'⟩ := order_comparison hw hv nz mer
  exact ⟨t,h,(congrArg (fun y : tower ↦ y.val.order) e.symm).trans e'⟩

theorem analytic_cuspOrder {N : ℕ} (hn : 0<N) {f : Functions N} {H : ℍ→ℂ}
    (rep : RepresentsFourier f H) (hol : MDiff H) (inv : ∀ g∈Gamma0 N, ∀ z : ℍ, H (g • z)=H z)
    (cusps : ∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm N H g) 0) (g : SL(2,ℤ)) :
    ∃ t : ℤ, HasCuspOrder N H g t ∧ cuspOrder f.toMul.val g=(t:ℚ)/gammaZeroCuspWidth N g := by
  obtain ⟨i,fi,ei⟩ := as_generator hn rep hol inv cusps
  let w := gammaZeroCuspWidth N g
  have hw : 0<w := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hn)
  obtain ⟨t,ord,eqn⟩ := order_at_width fi ei g hw (cusps g) (cuspPeriod hn inv g)
  exact ⟨t,⟨cusps g,ord⟩,eqn⟩

private theorem width_at_denominator {N : ℕ} (hn : 0<N) (g : SL(2,ℤ)) :
    gammaZeroCuspWidth N g=gammaZeroCuspWidth N (denominatorCusp (cuspLevelDivisor N hn g).val) := by
  let u := (g 1 0).natAbs
  let t := N.gcd u
  have ec : ((denominatorCusp t) 1 0).natAbs=t := Int.natAbs_natCast _
  have hg : N.gcd (u^2)=N.gcd (t^2) := Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) gcd_pow_right_dvd_pow_gcd)
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right N u) 2)))
  change N / N.gcd (u^2)=N / N.gcd (((denominatorCusp t) 1 0).natAbs^2)
  rw [ec,hg]

theorem divisor_cusp_orders {N : ℕ} (hn : 0<N) {f : Functions N} {H : ℍ→ℂ}
    (rep : RepresentsFourier f H) (hol : MDiff H) (inv : ∀ g∈Gamma0 N, ∀ z : ℍ, H (g • z)=H z)
    (cusps : ∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm N H g) 0) :
    ∃ y : LevelDivisors N → ℤ, ∀ g, HasCuspOrder N H g (y (cuspLevelDivisor N hn g)) := by
  let _ : NeZero N := ⟨hn.ne'⟩
  choose val certified ord using analytic_cuspOrder hn rep hol inv cusps
  refine ⟨fun s ↦ val (denominatorCusp s.val),fun g ↦ ?_⟩
  let s := cuspLevelDivisor N hn g
  let a := denominatorCusp s.val
  have same : cuspLevelDivisor N hn g = cuspLevelDivisor N hn a := by
    apply Subtype.ext
    change s.val=N.gcd (a 1 0).natAbs
    rw [show (a 1 0).natAbs=s.val from Int.natAbs_natCast _,Nat.gcd_eq_right (Nat.dvd_of_mem_divisors s.property)]
  have eqn := cuspOrder_denominator f.toMul.val same
  have width : gammaZeroCuspWidth N g=gammaZeroCuspWidth N a := width_at_denominator hn g
  have pos : 0<gammaZeroCuspWidth N a := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ hn)
  rw [ord g,ord a,width,div_left_inj' (by exact_mod_cast pos.ne')] at eqn
  have e : val g=val a := by exact_mod_cast eqn
  change HasCuspOrder N H g (val a)
  rw [← e]; exact certified g

/-- The full analytic modular-unit comparison for the genuine rational
open divisor and its actual p-adic specialization. -/
def analyticUnits (p : ℕ) [Fact p.Prime] {N : ℕ} (hn : 0<N) :
    LargePrime.AnalyticUnitShape p N (openDivisor hn.ne') ((padic p).comp (fourier N)) where
  toFourierComparison := fourierComparison p hn
  unitValue f hf := by
    obtain ⟨H,rep,hol,nv,inv,cs⟩ := open_unit_value hn f hf
    exact ⟨H,rep,hol,nv,inv,fun pos ↦ divisor_cusp_orders pos rep hol inv cs⟩

end OggCES.J0.RationalUnit
