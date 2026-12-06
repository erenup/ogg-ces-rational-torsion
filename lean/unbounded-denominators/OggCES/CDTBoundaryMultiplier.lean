module
public import OggCES.CDTTensorRank
public import OggCES.CDTGammaRadius
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! The normalized holomorphic multiplier used in the mean boundary form
of the arithmetic holonomy inequality. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Function Metric Complex Polynomial Filter MeasureTheory Real
open scoped Polynomial ComplexConjugate Topology

local notation "𝕋" => AddCircle (1:ℝ)
local notation "point" => fun t : 𝕋 ↦ (AddCircle.toCircle t : ℂ)

private theorem fourier_as_polynomials (f : C(𝕋,ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1)))) :
    ∃ P Q : ℂ[X], ∀ t : 𝕋, f t = P.eval (point t) + conj (Q.eval (point t)) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨n,rfl⟩ := h
    have hz (k : ℕ) (t : 𝕋) : AddCircle.fourier (k:ℤ) t = (point t)^k := by
      simp [AddCircle.fourier_apply,AddCircle.toCircle_nsmul]
    cases n with
    | ofNat n =>
      exact ⟨X^n,0,fun t ↦ by simpa using hz n t⟩
    | negSucc n =>
      refine ⟨0,X^(n+1),fun t ↦ ?_⟩
      change AddCircle.fourier (-((n+1:ℕ):ℤ)) t = _
      rw [AddCircle.fourier_neg,hz]
      simp
  | zero => exact ⟨0,0,by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨P,Q,h⟩ := hf
    obtain ⟨R,S,e⟩ := hg
    exact ⟨P+R,Q+S,fun t ↦ by simp [h,e]; ring⟩
  | smul a f _ hf =>
    obtain ⟨P,Q,e⟩ := hf
    refine ⟨C a * P, C (conj a) * Q,fun t ↦ ?_⟩
    simp [e, mul_add]

/-- Real parts of holomorphic polynomials approximate every continuous real
boundary datum uniformly on the unit circle. -/
theorem polynomial_real_part_approximation (b : C(Circle,ℝ)) {ε : ℝ} (pos : 0 < ε) :
    ∃ P : ℂ[X], ∀ z : Circle, |(P.eval (z:ℂ)).re - b z| < ε := by
  let g : C(𝕋,ℂ) := ⟨fun t ↦ (b (AddCircle.toCircle t) : ℂ),
    Complex.continuous_ofReal.comp (b.continuous.comp AddCircle.continuous_toCircle)⟩
  let S := Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1)))
  have dense : g ∈ closure (S : Set C(𝕋,ℂ)) := by
    change g ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from AddCircle.span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨f,hf,close⟩ := Metric.mem_closure_iff.mp dense ε pos
  obtain ⟨P,Q,eqn⟩ := fourier_as_polynomials f hf
  refine ⟨P+Q,fun z ↦ ?_⟩
  obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (T:=1) one_ne_zero).surjective z
  rw [AddCircle.homeomorphCircle_apply] at ht
  subst z
  have bound := (f-g).norm_coe_le_norm t
  have diff : ‖f-g‖ < ε := by simpa only [dist_eq_norm, norm_sub_rev] using close
  have re := (Complex.abs_re_le_norm ((f-g) t)).trans_lt (bound.trans_lt diff)
  simpa [g,eqn, sub_re, add_re] using re

def logarithmicMean (g : ℂ → ℂ) : ℝ :=
  circleAverage (fun z ↦ Real.log (max 1 ‖g z‖)) 0 1

private theorem boundary_log_continuous {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) :
    ContinuousOn (fun z ↦ Real.log (max 1 ‖g z‖)) (sphere 0 1) :=
  (continuousOn_const.sup hg.norm).log (fun _ _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne')

theorem logarithmicMean_nonneg (g : ℂ → ℂ) :
    0 ≤ logarithmicMean g := by
  change 0 ≤ circleAverage _ 0 1
  apply circleAverage_nonneg_of_nonneg
  intro z _
  exact Real.log_nonneg (le_max_left ..)

/-- The arithmetic holonomy multiplier with boundary size arbitrarily close
to the exponential of the circle mean of log⁺|g|. -/
theorem normalized_outer_multiplier {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ DiffContOnCl ℂ H (ball 0 1) ∧
      ∀ z ∈ sphere 0 1, ‖H z‖ ≤ Real.exp (logarithmicMean g+ε) ∧
        ‖H z*g z‖ ≤ Real.exp (logarithmicMean g+ε) := by
  let b : ℂ → ℝ := fun z ↦ Real.log (max 1 ‖g z‖)
  have hb : ContinuousOn b (sphere 0 1) := boundary_log_continuous hg
  let B : C(Circle,ℝ) := ⟨fun z ↦ b z, hb.comp_continuous continuous_subtypeVal (fun z ↦ z.property)⟩
  obtain ⟨P,h⟩ := polynomial_real_part_approximation B (half_pos pos)
  have bound (z : ℂ) (hz : z ∈ sphere 0 1) : |(P.eval z).re-b z| < ε/2 := h ⟨z,hz⟩
  let u : ℂ → ℝ := fun z ↦ (P.eval z).re
  have hu : Continuous u := Complex.continuous_re.comp P.continuous
  have cmean : circleAverage u 0 1 = u 0 :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (fun z _ ↦ (P.differentiable.analyticAt z).harmonicAt_re)
  have bi : CircleIntegrable b 0 1 := hb.circleIntegrable (by norm_num)
  have ci : CircleIntegrable (fun _ : ℂ ↦ ε/2) 0 1 := continuousOn_const.circleIntegrable (by norm_num)
  have pe : u 0 ≤ logarithmicMean g+ε/2 := by
    have est := circleAverage_mono (c:=0) (R:=1) (hu.continuousOn.circleIntegrable (by norm_num)) (bi.add ci)
      (fun z hz ↦ show u z ≤ b z + ε/2 by
        have c := (abs_lt.mp (bound z (by simpa using hz))).2
        dsimp only [u]
        linarith)
    rw [cmean,circleAverage_add bi ci,circleAverage_const] at est
    exact est
  let H : ℂ → ℂ := fun z ↦ Complex.exp (P.eval 0 - P.eval z)
  have dH : Differentiable ℂ H := Complex.differentiable_exp.comp ((differentiable_const (P.eval 0)).sub P.differentiable)
  refine ⟨H,by simp [H],⟨dH.differentiableOn,dH.continuous.continuousOn⟩,?_⟩
  intro z hz
  have logbound := (abs_lt.mp (bound z hz)).1
  have ep : Real.exp ((P.eval 0).re - (P.eval z).re + b z) ≤
      Real.exp (logarithmicMean g + ε) := by
    apply Real.exp_le_exp.mpr
    dsimp only [u] at pe
    linarith
  have px : 0 < max (1:ℝ) ‖g z‖ := zero_lt_one.trans_le (le_max_left ..)
  rw [Real.exp_add,show Real.exp (b z) = max 1 ‖g z‖ from Real.exp_log px] at ep
  have nh : ‖H z‖ = Real.exp ((P.eval 0).re-(P.eval z).re) := by simp [H,Complex.norm_exp]
  have upper : ‖H z‖*max 1 ‖g z‖ ≤ _ := nh ▸ ep
  refine ⟨?_,?_⟩
  · exact (le_mul_of_one_le_right (norm_nonneg _) (le_max_left ..)).trans upper
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _)).trans upper

/-- Mean boundary form of the tensor rank bound for actual integral formal expansions. -/
theorem mean_holonomy_rank_bound {I K : Type*} [Fintype I] [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) (f : I → PowerSeries ℤ)
    (indep : LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i))) {u : PowerSeries ℂ}
    {r B T Q : ℝ} (a : TwoDiscs p u r 1 Q) (v : ∀ i, TwoDiscs (f i) u r B T)
    (hr : 0 < r) (r1 : r ≤ 1) (hB : 1 ≤ B) (hT : 0 < T) (hQ : 1 ≤ Q)
    (expand : 1 ≤ ‖u.constantCoeff‖) :
    Fintype.card I * Real.log ‖u.constantCoeff‖ ≤ 12 * logarithmicMean a.outer := by
  have reg : ContinuousOn a.outer (sphere 0 1) :=
    a.outer_regular.continuousOn.mono (by rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]; exact sphere_subset_closedBall)
  by_contra! bad
  let ε := (Fintype.card I * Real.log ‖u.constantCoeff‖ - 12*logarithmicMean a.outer)/24
  have pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨H,h₀,hH,size⟩ := normalized_outer_multiplier reg pos
  have Q' : 1 ≤ Real.exp (logarithmicMean a.outer + ε) :=
    Real.one_le_exp (by linarith [logarithmicMean_nonneg a.outer])
  have est := weighted_tensor_rank_bound embed p parameter f indep a v hr r1 hB hT hQ Q' expand H hH h₀ size
  rw [Real.log_exp] at est
  dsimp [ε] at est
  linarith

/-- Quantitative application at the radius used for the level-N punctured-disc
cover. The geometric calculation still has to identify its derivative with the
Gamma ratio and bound the circle mean of its parameter. -/
theorem rank_at_gamma_radius {I K : Type*} [Fintype I] [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) (f : I → PowerSeries ℤ)
    (indep : LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i))) {u : PowerSeries ℂ}
    {r B T Q : ℝ} (a : TwoDiscs p u r 1 Q) (v : ∀ i, TwoDiscs (f i) u r B T)
    (hr : 0 < r) (r1 : r ≤ 1) (hB : 1 ≤ B) (hT : 0 < T) (hQ : 1 ≤ Q)
    {N : ℕ} (level : 2 ≤ N)
    (derivative : (1-((N:ℝ)⁻¹)^3/4)*normalizedGammaFactor N ≤ ‖u.constantCoeff‖) :
    (Fintype.card I : ℝ) ≤ 108*(N:ℝ)^3*logarithmicMean a.outer := by
  let x := ((N:ℝ)⁻¹)^3
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have nx : 0 < x := by dsimp [x]; positivity
  have cap : x ≤ 1 := pow_le_one₀ (inv_nonneg.mpr np.le)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N by omega)))
  have fac : 1 + x/8 ≤ ‖u.constantCoeff‖ := (gamma_factor_after_shrinking level).trans derivative
  have logb : x/9 ≤ Real.log ‖u.constantCoeff‖ := calc
    _ ≤ 2*(x/8)/(x/8+2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg nx.le (sub_nonneg.mpr cap)]
    _ ≤ Real.log (1+x/8) := Real.le_log_one_add_of_nonneg (by positivity)
    _ ≤ _ := Real.log_le_log (by positivity) fac
  have b := mean_holonomy_rank_bound embed p parameter f indep a v hr r1 hB hT hQ (by linarith : 1 ≤ ‖u.constantCoeff‖)
  have h := (mul_le_mul_of_nonneg_left logb (Nat.cast_nonneg (Fintype.card I))).trans b
  dsimp [x] at h
  rw [inv_pow] at h
  have nn : 0 < (N:ℝ)^3 := pow_pos np _
  field_simp [nn.ne'] at h
  linarith

end OggCES.CDT
