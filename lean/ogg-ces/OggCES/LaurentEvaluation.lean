import OggCES.JGeneratedFieldDescent
import OggCES.MeromorphicGammaZeroField

/-! # Evaluation and uniqueness of convergent Laurent expansions -/

section
noncomputable section

namespace OggCES.J0.LaurentEvaluation

open Filter Function UpperHalfPlane ModularForm
open scoped Topology MatrixGroups

def Evaluates (L : LaurentSeries ℂ) (q v : ℂ) : Prop :=
  HasSum (fun i : ℤ ↦ L.coeff i * q ^ i) v

theorem Evaluates.add {A B : LaurentSeries ℂ} {q a b : ℂ} (ha : Evaluates A q a)
    (hb : Evaluates B q b) : Evaluates (A+B) q (a+b) := by
  simpa only [Evaluates, HahnSeries.coeff_add, add_mul] using HasSum.add ha hb

theorem Evaluates.sub {A B : LaurentSeries ℂ} {q a b : ℂ} (ha : Evaluates A q a)
    (hb : Evaluates B q b) : Evaluates (A-B) q (a-b) := by
  simpa only [Evaluates, HahnSeries.coeff_sub, sub_mul] using HasSum.sub ha hb

set_option maxHeartbeats 260000 in
theorem Evaluates.mul {A B : LaurentSeries ℂ} {q a b : ℂ} (hq : q ≠ 0)
    (ha : Evaluates A q a) (hb : Evaluates B q b) : Evaluates (A*B) q (a*b) := by
  classical
  let uv (p : ℤ × ℤ) := (A.coeff p.1 * q^p.1) * (B.coeff p.2 * q^p.2)
  let u (i : ℤ) := A.coeff i * q ^ i
  let v (i : ℤ) := B.coeff i * q ^ i
  change HasSum u a at ha
  change HasSum v b at hb
  have su : Summable fun i ↦ ‖u i‖ := ha.summable.norm
  have sv : Summable fun i ↦ ‖v i‖ := hb.summable.norm
  have suv : Summable uv := summable_mul_of_summable_norm (f := u) (g := v) su sv
  have S : HasSum uv (a*b) := HasSum.mul (f := u) (g := v) ha hb suv
  let deg (p : ℤ × ℤ) := p.1+p.2
  apply (S.tsum_fiberwise deg).congr_fun
  intro n
  let s := Finset.antidiagonal A.isPWO_support B.isPWO_support n
  rw [_root_.tsum_subtype, tsum_eq_sum (s := s) (fun p hp ↦ ?_), HahnSeries.coeff_mul, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro p hp
    have hn := (Finset.mem_antidiagonal.mp hp).2.2
    rw [Set.indicator_of_mem (show p ∈ deg ⁻¹' {n} from hn), ← hn, zpow_add₀ hq]
    dsimp [uv]
    ring
  · by_cases h : deg p = n
    · rw [Set.indicator_of_mem (show p ∈ deg ⁻¹' {n} from h)]
      by_cases hA : A.coeff p.1 = 0
      · simp [uv,hA]
      · have hB : B.coeff p.2 = 0 := by
          by_contra ne
          exact hp (Finset.mem_antidiagonal.mpr ⟨hA, ne, h⟩)
        simp [uv,hB]
    · exact Set.indicator_of_notMem (show p ∉ deg ⁻¹' {n} from h) _

theorem eval_C (c q : ℂ) : Evaluates (HahnSeries.C c) q c := by
  unfold Evaluates
  convert hasSum_single (f := fun i : ℤ ↦ (HahnSeries.C c : LaurentSeries ℂ).coeff i * q^i)
    (0 : ℤ) (fun i hi ↦ ?_) using 1
  · simp [HahnSeries.C_apply]
  · simp [HahnSeries.C_apply, hi]

/-- Removing all exponents below the order gives an ordinary convergent power
series, with sum divided by the nonzero power of the parameter. -/
theorem Evaluates.regular {L : LaurentSeries ℂ} {q v : ℂ} (hq : q ≠ 0) (h : Evaluates L q v) :
    HasSum (fun n : ℕ ↦ (L.powerSeriesPart.coeff n) * q^n) (v / q^L.order) := by
  let i (n : ℕ) : ℤ := L.order + n
  have inj : Injective i := by intro n m e; dsimp [i] at e; omega
  have re := (inj.hasSum_iff (f := fun k : ℤ ↦ L.coeff k * q^k) (fun k hk ↦ ?_)).mpr h
  · apply (re.div_const (q^L.order)).congr_fun
    intro n
    simp only [comp_apply, i, LaurentSeries.powerSeriesPart_coeff, zpow_add₀ hq, zpow_natCast]
    field_simp
  · suffices L.coeff k = 0 by simp [this]
    by_contra ne
    have le := HahnSeries.order_le_of_coeff_ne_zero ne
    exact hk ⟨(k-L.order).toNat, by dsimp [i]; omega⟩

/-- If the Laurent expansion vanishes on a punctured neighbourhood, every
coefficient vanishes. Rescaling to the unit disc reduces this to q-expansion uniqueness. -/
theorem eq_zero_of_zero_germ (L : LaurentSeries ℂ)
    (h : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Evaluates L q 0) : L = 0 := by
  obtain ⟨ρ, hρ, ball⟩ := Metric.mem_nhdsWithin_iff.mp h
  let c (n : ℕ) := L.powerSeriesPart.coeff n * (ρ : ℂ)^n
  have H (z : ℍ) : HasSum (fun n ↦ c n • Periodic.qParam 1 z ^ n) (0 : ℂ) := by
    let q := Periodic.qParam 1 z
    have nz : (ρ : ℂ)*q ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Periodic.qParam_ne_zero _)
    have small : ‖(ρ : ℂ)*q‖ < ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact (mul_lt_mul_of_pos_left (Periodic.norm_qParam_lt_one one_pos z.im_pos) hρ).trans_eq (mul_one ρ)
    have E := (ball ⟨mem_ball_zero_iff.mpr small, nz⟩).regular nz
    simpa only [c, smul_eq_mul, mul_pow, zero_div, q, mul_assoc] using E
  have H0 := ModularFormClass.qExpansion_coeff_unique (f := (0 : ModularForm 𝒮ℒ 0))
    one_pos one_mem_strictPeriods_SL H 0
  have lead : L.leadingCoeff = 0 := by
    simpa [c, HahnSeries.leadingCoeff_eq, UpperHalfPlane.qExpansion_zero] using H0
  exact HahnSeries.leadingCoeff_eq_zero.mp lead

theorem Evaluates.pow {A : LaurentSeries ℂ} {q a : ℂ} (hq : q ≠ 0)
    (ha : Evaluates A q a) (n : ℕ) : Evaluates (A^n) q (a^n) := by
  induction n with
  | zero => simpa using eval_C 1 q
  | succ n ih => simpa only [pow_succ] using ih.mul hq ha

theorem eval₂vars {X Y : LaurentSeries ℂ} {q x y : ℂ} (hq : q ≠ 0)
    (hx : Evaluates X q x) (hy : Evaluates Y q y) (P : Polynomial (Polynomial ℂ)) :
    Evaluates (LaurentDescent.eval₂vars X Y P) q ((P.map (Polynomial.evalRingHom x)).eval y) := by
  have inner (p : Polynomial ℂ) : Evaluates (p.eval₂ HahnSeries.C X) q (p.eval x) := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simpa only [Polynomial.eval₂_add, Polynomial.eval_add] using hp.add hr
    | monomial i c =>
      simpa only [Polynomial.eval₂_monomial, Polynomial.eval_monomial] using
        (eval_C c q).mul hq (hx.pow hq i)
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simpa only [map_add, Polynomial.map_add, Polynomial.eval_add] using hp.add hr
  | monomial i c =>
    simpa only [LaurentDescent.eval₂vars, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.coe_evalRingHom] using
      (inner c).mul hq (hy.pow hq i)

abbrev polySeries {N : ℕ} (hn : 0 < N) (P : Polynomial (Polynomial ℂ)) :=
  LaurentDescent.eval₂vars (JFourier.asLaurent ℂ IntegralFourier.j)
    (JFourier.asLaurent ℂ (IntegralFourier.substitute N hn.ne' IntegralFourier.j)) P

theorem eval_poly {N : ℕ} (hn : 0 < N) (P : Polynomial (Polynomial ℂ)) (z : ℍ) :
    Evaluates (polySeries hn P) (Periodic.qParam 1 z) (evaluateOnGammaZero hn P z) := by
  have j := JFourier.hasSum_laurentSeries 1 one_pos z
  have one : dilatePoint 1 one_pos z = z := by ext; simp [dilatePoint]
  rw [one, IntegralFourier.substitute_one] at j
  exact eval₂vars (Periodic.qParam_ne_zero _) j (JFourier.hasSum_laurentSeries N hn z) P

def invPoint (q : ℂ) : ℍ := ofComplex (Periodic.invQParam 1 q)

theorem param_invPoint {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    Periodic.qParam 1 (invPoint q) = q := by
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one (h := 1) one_pos hq' hq
  simpa only [invPoint, ofComplex_apply_of_im_pos pos] using (Periodic.qParam_right_inv one_ne_zero hq)

/-- An analytic polynomial relation in j(z), j(Nz) is a relation in the Laurent field. -/
theorem eval₂vars_eq_zero {N : ℕ} (hn : 0 < N) (P : Polynomial (Polynomial ℂ))
    (vanishes : ∀ z : ℍ, evaluateOnGammaZero hn P z = 0) :
    LaurentDescent.eval₂vars (JFourier.asLaurent ℂ IntegralFourier.j)
      (JFourier.asLaurent ℂ (IntegralFourier.substitute N hn.ne' IntegralFourier.j)) P = 0 := by
  apply eq_zero_of_zero_germ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hs
  simpa only [param_invPoint hq (mem_ball_zero_iff.mp hs), vanishes]
    using eval_poly hn P (invPoint q)

theorem polynomial_cusp_meromorphic {N : ℕ} (hn : 0 < N) (P : Polynomial (Polynomial ℂ)) :
    MeromorphicAt (evaluateOnGammaZero hn P ∘ invPoint) 0 := by
  let J := fun q : ℂ ↦ analyticJUnit q / q
  have hj : MeromorphicAt J 0 := analyticJUnit_analytic.meromorphicAt.div analyticAt_id.meromorphicAt
  have hd : MeromorphicAt (fun q : ℂ ↦ J (q^N)) 0 := by
    have h : MeromorphicAt J ((fun q : ℂ ↦ q^N) 0) := by simpa [zero_pow hn.ne'] using hj
    exact h.comp_analyticAt (g := fun q : ℂ ↦ q^N) (x := 0) (by fun_prop)
  have poly (p : Polynomial (Polynomial ℂ)) :
      MeromorphicAt (fun q : ℂ ↦ (p.map (Polynomial.evalRingHom (J q))).eval (J (q^N))) 0 := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simpa only [Polynomial.map_add, Polynomial.eval_add] using! hp.add hr
    | monomial i c =>
      simpa only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.coe_evalRingHom] using!
        (polynomial_eval_meromorphicAt_zero c hj).mul (hd.pow i)
  apply (MeromorphicAt.meromorphicAt_congr (g := fun q : ℂ ↦
    (P.map (Polynomial.evalRingHom (J q))).eval (J (q^N))) ?_).mpr (poly P)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hs
  have qi := param_invPoint hq (mem_ball_zero_iff.mp hs)
  have qd : Periodic.qParam 1 (dilatePoint N hn (invPoint q)) = q^N := by
    conv_rhs => rw [← qi]
    simp only [Periodic.qParam, dilatePoint, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [comp_apply, evaluateOnGammaZero, analyticJ_eq_unit_div_q, qi, qd, J]

/-- Rational Laurent expansion at infinity in the ordinary parameter exp(2πiz),
allowing a finite principal part and convergence on any punctured neighbourhood. -/
def HasRationalExpansion (R : ℂ → ℂ) (f : LaurentSeries ℚ) : Prop :=
  ∀ᶠ q in 𝓝[≠] (0 : ℂ), Evaluates (LaurentDescent.complexify f) q (R (Periodic.invQParam 1 q))

/-- The analytic rational expression in the two j-functions, with a nonzero
denominator somewhere on ℍ, descends to the rational Laurent function field. -/
theorem generatedField_of_germs {N : ℕ} (hn : 0 < N) {R : ℂ → ℂ} {f : LaurentSeries ℚ}
    (normal : MeromorphicNFOn R {z | 0 < z.im}) (expansion : HasRationalExpansion R f)
    (A B : Polynomial (Polynomial ℂ)) (nz : ∃ z : ℍ, evaluateOnGammaZero hn B z ≠ 0)
    (rel : ∀ z : ℍ, R =ᶠ[𝓝[≠] (z : ℂ)] (evaluateOnGammaZero hn A / evaluateOnGammaZero hn B) ∘ ofComplex) :
    f ∈ JFourier.generatedField ℚ N hn.ne' := by
  obtain ⟨w, hw⟩ := nz
  have nonzero : polySeries hn B ≠ 0 := by
    intro h
    have e := eval_poly hn B w
    rw [h] at e
    exact hw ((by simpa [Evaluates] using e : HasSum (fun _ : ℤ ↦ (0 : ℂ)) _).unique hasSum_zero)
  have small : ∀ᶠ q : ℂ in 𝓝[≠] 0, ‖q‖ < 1 := mem_nhdsWithin_of_mem_nhds (by
    simpa [Metric.ball, dist_zero_right] using (Metric.ball_mem_nhds (0 : ℂ) one_pos))
  have nb : ∀ᶠ q : ℂ in 𝓝[≠] 0, evaluateOnGammaZero hn B (invPoint q) ≠ 0 := by
    apply (polynomial_cusp_meromorphic hn B).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    apply nonzero (eq_zero_of_zero_germ _ ?_)
    filter_upwards [h, small, self_mem_nhdsWithin] with q zero hs hq
    have eb := eval_poly hn B (invPoint q)
    rw [param_invPoint hq hs, show evaluateOnGammaZero hn B (invPoint q) = 0 from zero] at eb
    exact eb
  have zero : polySeries hn B * LaurentDescent.complexify f - polySeries hn A = 0 := by
    apply eq_zero_of_zero_germ
    filter_upwards [nb, small, self_mem_nhdsWithin, expansion] with q bn hs hq e
    let z := invPoint q
    have pos := Periodic.im_invQParam_pos_of_norm_lt_one (h := 1) one_pos hs hq
    have zq : (z : ℂ) = Periodic.invQParam 1 q := by simp [z, invPoint, ofComplex_apply_of_im_pos pos]
    have qi := param_invPoint hq hs
    have analytic (p : Polynomial (Polynomial ℂ)) : AnalyticAt ℂ (evaluateOnGammaZero hn p ∘ ofComplex) (z : ℂ) :=
      (UpperHalfPlane.mdifferentiable_iff.mp (evaluateOnGammaZero_holomorphic hn p)).analyticAt
        (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    have b' : (evaluateOnGammaZero hn B ∘ ofComplex) (z : ℂ) ≠ 0 := by simpa [z] using bn
    have rat := (((normal z.im_pos).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ((analytic A).div (analytic B) b').meromorphicNFAt).mp (rel z)).eq_of_nhds
    change R (z : ℂ) = evaluateOnGammaZero hn A (ofComplex (z : ℂ)) /
      evaluateOnGammaZero hn B (ofComplex (z : ℂ)) at rat
    rw [ofComplex_apply, zq] at rat
    have cross : R (Periodic.invQParam 1 q) * evaluateOnGammaZero hn B (invPoint q) =
        evaluateOnGammaZero hn A (invPoint q) := (eq_div_iff bn).mp rat
    have eb := eval_poly hn B (invPoint q)
    have ea := eval_poly hn A (invPoint q)
    rw [qi] at ea eb
    simpa only [mul_comm (evaluateOnGammaZero hn B (invPoint q)), cross, sub_self] using
      (eb.mul hq e).sub ea
  have eqn := sub_eq_zero.mp zero
  have hc : LaurentDescent.complexify f ∈ JFourier.generatedField ℂ N hn.ne' := by
    rw [show LaurentDescent.complexify f = polySeries hn A / polySeries hn B from
      (eq_div_iff nonzero).mpr ((mul_comm ..).trans eqn)]
    exact div_mem (LaurentDescent.eval₂vars_mem _ _ A) (LaurentDescent.eval₂vars_mem _ _ B)
  exact (JFourier.generatedField_descent N hn.ne' f).mp hc

/-- A Γ₀(N)-invariant meromorphic function with rational Laurent expansion,
meromorphic cusps, and finite algebraic j-support for its poles belongs to ℚ(j,j_N). -/
theorem gammaZero_rational_laurent (N : ℕ) [NeZero N] {R : ℂ → ℂ} {f : LaurentSeries ℚ}
    (normal : MeromorphicNFOn R {z | 0 < z.im}) (expansion : HasRationalExpansion R f)
    (inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, R ((g • z : ℍ) : ℂ) = R z)
    (cusps : ∀ g : SL(2,ℤ), MeromorphicAt (cuspFunction N (fun z : ℍ ↦ R ((g • z : ℍ) : ℂ))) 0)
    (s : Finset ℂ) (m : ℂ → ℕ) (alg : ∀ a ∈ s, IsAlgebraic ℤ a)
    (support : ∀ z : ℍ, analyticJ z ∉ s → 0 ≤ meromorphicOrderAt R (z : ℂ))
    (bound : ∀ z : ℍ, analyticJ z ∈ s → 0 ≤ (m (analyticJ z) : WithTop ℤ) + meromorphicOrderAt R (z : ℂ)) :
    f ∈ JFourier.generatedField ℚ N (NeZero.ne N) := by
  obtain ⟨A, B, nz, rel⟩ := gammaZero_meromorphic_function_rational N normal inv cusps s m alg support bound
  exact generatedField_of_germs (Nat.pos_of_ne_zero (NeZero.ne N)) normal expansion A B nz rel

end OggCES.J0.LaurentEvaluation
