import OggCES.ActualIntegralUnitComparison

/-! Comparison of a rational modular unit and an integral Laurent expansion
with arbitrary complex leading coefficient. The leading coefficient is recovered
as a rational number from the actual rational Laurent series. -/

section
noncomputable section
namespace OggCES.J0.RationalUnit
open UpperHalfPlane Function Filter PowerSeries ModularForm CongruenceSubgroup CongruenceFourier
  FourierDivisor IntegralFourier TraceCongruence LaurentEvaluation
open scoped MatrixGroups Manifold Topology

/-- The interior germs and the width-one Laurent expansion belong to the same
rational function. -/
structure RepresentsFourier {N : ℕ} (f : Functions N) (H : ℍ → ℂ) : Prop where
  interior : ∀ z : ℍ, (interiorGerm z (rationalFixedEmbedding N f.toMul.val).val).val =
    (↑(H ∘ ofComplex) : Germ (𝓝[≠] (z:ℂ)) ℂ)
  atCusp : ∀ᶠ q in 𝓝[≠] (0:ℂ),
    Evaluates (JFourier.asLaurent ℂ f.toMul.val.val) q (H (invPoint q))

private theorem normalized_eval {H : ℍ→ℂ} (c : ℂ) (b : ℤ) (u : (PowerSeries ℤ)ˣ)
    (hc : c≠0)
    (an : AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z/(c*(Periodic.qParam 1 z)^b))) 0)
    (exp : qExpansion 1 (fun z : ℍ ↦ H z/(c*(Periodic.qParam 1 z)^b))=u.val.map (Int.castRingHom ℂ)) :
    ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates
      (HahnSeries.C c * JFourier.asLaurent ℂ (integralFraction b u)) q (H (invPoint q)) := by
  let U := cuspFunction 1 (fun z : ℍ ↦ H z/(c*(Periodic.qParam 1 z)^b))
  have tay : taylorAtZero U=u.val.map (Int.castRingHom ℂ) := by
    rw [← exp]
    ext i
    simp [U,taylorAtZero,qExpansion_coeff]
  have ser : JFourier.asLaurent ℂ (integralFraction b u)=PadicDisc.pack b (taylorAtZero U) := by
    change classicalLaurent (specialize ℂ _) = _
    rw [specialized,classicalLaurent_germ,tay]
    simp
  filter_upwards [PadicDisc.taylor_eval (show AnalyticAt ℂ U 0 from an),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q eqv neq small
  have nq : q≠0 := neq
  have qv := param_invPoint nq (by simpa [Metric.mem_ball,dist_zero_right] using small)
  have val : U q=H (invPoint q)/(c*q^b) := by
    change Periodic.cuspFunction 1 _ q = _
    rw [Periodic.cuspFunction_eq_of_nonzero _ _ nq]
    change H (invPoint q) / (c*Periodic.qParam 1 (invPoint q)^b) = _
    rw [qv]
  have E := (eval_C c q).mul nq (PadicDisc.pack_eval (b:=b) nq eqv)
  rw [ser,← show c*(q^b*U q)=H (invPoint q) by rw [val]; field_simp [hc,zpow_ne_zero b nq]]
  exact E

private theorem recognized_scalar {x : K} (b : ℤ) (u : (PowerSeries ℤ)ˣ) (c : ℂ)
    (h : JFourier.asLaurent ℂ x = HahnSeries.C c * JFourier.asLaurent ℂ (integralFraction b u)) :
    ∃ d : ℚ, (d : ℂ)=c ∧ x=(d : K)*integralFraction b u := by
  have non : integralFraction b u ≠ 0 := mul_ne_zero
    (zpow_ne_zero b ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr u.ne_zero)
  let v := x/integralFraction b u
  have e : JFourier.asLaurent ℂ v=HahnSeries.C c := by
    rw [show v=_ from rfl,map_div₀,h,mul_div_cancel_right₀ _ ((map_ne_zero _).mpr non)]
  let d := (JFourier.asLaurent ℚ v).coeff 0
  have cd : (d:ℂ)=c := by
    have z := congrArg (fun Z : LaurentSeries ℂ ↦ Z.coeff 0) e
    rwa [← FourierBaseChange.coefficients_asLaurent,FourierBaseChange.coefficients_apply,HahnSeries.C_apply,
      HahnSeries.coeff_single_same] at z
  refine ⟨d,cd,?_⟩
  have vv : v=(d:K) := by
    apply (JFourier.asLaurent ℂ).injective
    rw [e,map_ratCast,← cd,map_ratCast]
  exact (div_eq_iff non).mp vv

theorem RepresentsFourier.power {N : ℕ} {f : Functions N} {H : ℍ → ℂ}
    (rep : RepresentsFourier f H) (m : ℕ) : RepresentsFourier (m • f) (H^m) := by
  constructor
  · intro z
    change (interiorGerm z ((rationalFixedEmbedding N (f.toMul.val ^ m)).val)).val = _
    rw [map_pow]
    change (interiorGerm z ((rationalFixedEmbedding N f.toMul.val).val ^ m)).val = _
    rw [map_pow]
    change (interiorGerm z (rationalFixedEmbedding N f.toMul.val).val).val ^m = _
    rw [rep.interior z]
    rfl
  · filter_upwards [rep.atCusp,self_mem_nhdsWithin] with q eqv nq
    change Evaluates (JFourier.asLaurent ℂ (f.toMul.val.val^m)) q _
    rw [map_pow]
    exact eqv.pow (show q≠0 from nq) m

theorem RepresentsFourier.open_zero {N : ℕ} (hn : 0<N) {f : Functions N} {H : ℍ → ℂ}
    (rep : RepresentsFourier f H) (hol : MDiff H) (nv : ∀ z, H z≠0) : openDivisor hn.ne' f=0 := by
  ext v
  obtain ⟨z,m,hm,_,scale⟩ := OpenPlace.closed_point_lift hn v
  have loc := scale (FourierDivisor.function hn.ne' f.toMul.val)
  have analytic := (UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have ord : meromorphicOrderAt (H ∘ ofComplex) (z:ℂ)=0 := by
    rw [analytic.meromorphicOrderAt_eq,analytic.analyticOrderAt_eq_zero.mpr (by simpa using nv z)]
    rfl
  have one : ComplexFourier.interiorValuation hn z (FourierDivisor.function hn.ne' f.toMul.val)=1 := by
    change DiscCenter.expNegOrder (DiscCenter.germOrder (z:ℂ)
      (ComplexFourier.rationalRealization hn z (FourierDivisor.functionHom hn.ne' f.toMul.val)).val)=1
    rw [← interiorGerm_rational,rep.interior]
    change DiscCenter.expNegOrder (meromorphicOrderAt (H ∘ ofComplex) (z:ℂ))=1
    rw [ord,← WithTop.coe_zero,DiscCenter.expNegOrder_coe,neg_zero,WithZero.exp_zero]
  rw [one,WithZero.log_one,neg_zero,eq_comm,mul_eq_zero] at loc
  exact loc.resolve_left hm.ne'

theorem RepresentsFourier.leading_constant {N : ℕ} {f : Functions N} {H : ℍ → ℂ}
    (rep : RepresentsFourier f H) (c : ℂ) (b : ℤ) (u : (PowerSeries ℤ)ˣ) (hc : c≠0)
    (an : AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z/(c*(Periodic.qParam 1 z)^b))) 0)
    (exp : qExpansion 1 (fun z : ℍ ↦ H z/(c*(Periodic.qParam 1 z)^b))=u.val.map (Int.castRingHom ℂ)) :
    ∃ d : ℚ, (d : ℂ)=c ∧ f.toMul.val.val=(d : K)*integralFraction b u := by
  apply recognized_scalar
  apply sub_eq_zero.mp
  apply eq_zero_of_zero_germ
  filter_upwards [rep.atCusp,normalized_eval c b u hc an exp] with q h g
  simpa using h.sub g

/-- Actual comparison of arbitrary complex leading scalars and Euler units
with specialization of the same rational unit at every finite prime. -/
def fourierComparison (p : ℕ) [Fact p.Prime] {N : ℕ} (hn : 0<N) :
    LargePrime.FourierComparison p N (openDivisor hn.ne') ((padic p).comp (fourier N)) where
  represents := RepresentsFourier
  rationalLift H b u hol _ inv cs h₁ an exp := by
    obtain ⟨f,rep,eqv⟩ := lift hn b u hol inv cs h₁ an exp
    refine ⟨f,⟨?_,?_⟩⟩
    · obtain ⟨i,hi,hf⟩ := rep
      intro z
      rw [← hf,interiorGerm_generator,← hi]
      rfl
    · rw [eqv]
      simpa using (normalized_eval 1 b u one_ne_zero (by simpa using an) (by simpa using exp))
  open_divisor _ _ rep hol nv := rep.open_zero hn hol nv
  powers _ _ rep m := rep.power m
  laurent f _ rep c b u hc _ an exp := by
    obtain ⟨d,hd,eqn⟩ := rep.leading_constant c b u hc an exp
    have nd : d≠0 := by rintro rfl; simp_all
    have num := Rat.num_ne_zero.mpr nd
    refine ⟨d.num,d.den,Int.cast_ne_zero.mpr num,Nat.cast_ne_zero.mpr d.den_ne_zero,?_⟩
    apply Units.ext
    change specialize ℤ_[p] f.toMul.val.val = _
    rw [eqn,map_mul,map_ratCast,Rat.cast_def]
    simp [integralFraction,Weierstrass.parameter,Weierstrass.seriesUnit,mul_assoc]

end OggCES.J0.RationalUnit
