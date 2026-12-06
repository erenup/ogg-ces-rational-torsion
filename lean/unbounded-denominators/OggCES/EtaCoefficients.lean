module

public import OggCES.EtaCusps
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Integral Taylor coefficients of the normalized eta quotient

The Euler product is approached locally uniformly by polynomials with
integer coefficients. Convergence of all derivatives and closedness of
the integers in the complex plane give integral Taylor coefficients.
The constant term one permits negative exponents over the integers.
-/

@[expose] public section
noncomputable section

namespace OggCES.J0

open Filter Polynomial
open scoped Topology Polynomial PowerSeries

/-- Taylor series at the origin in a complex coordinate. -/
def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => 1 / (n.factorial : ℂ) * iteratedDeriv n f 0

theorem taylorAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (f*g) = taylorAtZero f * taylorAtZero g := by
  ext n
  simp only [taylorAtZero, PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

private theorem iteratedDeriv_polynomial (P : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => P.eval z) = fun z => (derivative^[k] P).eval z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Polynomial.deriv, Function.iterate_succ_apply']

private theorem taylorAtZero_polynomial (P : ℂ[X]) (n : ℕ) :
    (taylorAtZero (fun z => P.eval z)).coeff n = P.coeff n := by
  simp [taylorAtZero, iteratedDeriv_polynomial, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    Nat.descFactorial_self, nsmul_eq_mul, Nat.factorial_ne_zero]

theorem taylorAtZero_one : taylorAtZero (1 : ℂ → ℂ) = 1 := by
  ext n
  simpa [Polynomial.coeff_one, Pi.one_def] using taylorAtZero_polynomial (1 : ℂ[X]) n

theorem taylorAtZero_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorAtZero f = taylorAtZero g := by
  ext n
  simp [taylorAtZero, h.iteratedDeriv_eq n]

/-- Polynomial partial product for the dilation by d. -/
def partialEuler (d : ℕ) (s : Finset ℕ) : ℤ[X] :=
  ∏ k ∈ s, (1 - X ^ (d * (k+1)))

private theorem partialEuler_eval (d : ℕ) (s : Finset ℕ) (z : ℂ) :
    ((partialEuler d s).map (Int.castRingHom ℂ)).eval z =
      ∏ k ∈ s, (1 - (z ^ d) ^ (k+1)) := by
  simp [partialEuler, Polynomial.map_prod, Polynomial.eval_prod, pow_mul]

/-- Finite Euler products converge coefficientwise to the complex Taylor series. -/
theorem tendsto_partialEuler_coeff (d : ℕ) (hd : 0 < d) (n : ℕ) :
    Tendsto (fun s => ((partialEuler d s).coeff n : ℂ)) atTop
      (𝓝 ((taylorAtZero (fun z => eulerUnit (z ^ d))).coeff n)) := by
  let disc := Metric.ball (0 : ℂ) 1
  let P (s : Finset ℕ) := (partialEuler d s).map (Int.castRingHom ℂ)
  let F (s : Finset ℕ) (z : ℂ) := (P s).eval z
  let f (z : ℂ) := eulerUnit (z ^ d)
  have maps : Set.MapsTo (fun z : ℂ => z ^ d) disc disc := by
    intro z hz
    simp only [disc, Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hd.ne'
  have conv : TendstoLocallyUniformlyOn F f atTop disc := by
    have h := ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.comp
      (fun z : ℂ => z ^ d) maps (by fun_prop)
    simpa [F, f, P, eulerUnit, Function.comp_def, partialEuler_eval,
      hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] using h
  have convDeriv (k : ℕ) : TendstoLocallyUniformlyOn (fun s => iteratedDeriv k (F s))
      (iteratedDeriv k f) atTop disc := by
    induction k with
    | zero => simpa using conv
    | succ k ih =>
      simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv
        (.of_forall fun s => by dsimp only [F]; rw [iteratedDeriv_polynomial]; fun_prop) Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ disc := Metric.mem_ball_self zero_lt_one
  have lim := (convDeriv n).tendsto_at h0
  have tlim : Tendsto (fun s => (taylorAtZero (F s)).coeff n) atTop (𝓝 ((taylorAtZero f).coeff n)) :=
    by simpa only [taylorAtZero, PowerSeries.coeff_mk] using
      (tendsto_const_nhds (x := (1 / (n.factorial : ℂ)))).mul lim
  apply tlim.congr' (.of_forall fun s => ?_)
  simpa [F, P] using taylorAtZero_polynomial (P s) n

theorem euler_dilated_coeff_integral (d : ℕ) (hd : 0 < d) (n : ℕ) :
    ∃ a : ℤ, (a : ℂ) = (taylorAtZero (fun z => eulerUnit (z ^ d))).coeff n := by
  apply Complex.isClosed_range_intCast.mem_of_tendsto (tendsto_partialEuler_coeff d hd n)
  exact .of_forall fun s => ⟨(partialEuler d s).coeff n, rfl⟩

private def HasIntegralTaylorUnit (f : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ f 0 = 1 ∧ ∃ u : (PowerSeries ℤ)ˣ,
    taylorAtZero f = PowerSeries.map (Int.castRingHom ℂ) u.val

private theorem integralTaylorUnit_one : HasIntegralTaylorUnit (1 : ℂ → ℂ) :=
  ⟨analyticAt_const, rfl, 1, by simpa using taylorAtZero_one⟩

private theorem integralTaylorUnit_mul {f g : ℂ → ℂ}
    (hf : HasIntegralTaylorUnit f) (hg : HasIntegralTaylorUnit g) :
    HasIntegralTaylorUnit (f*g) := by
  obtain ⟨af, f0, u, hu⟩ := hf
  obtain ⟨ag, g0, v, hv⟩ := hg
  exact ⟨af.mul ag, by simp [f0, g0], u*v, by simp [taylorAtZero_mul af ag, hu, hv]⟩

private theorem integralTaylorUnit_inv {f : ℂ → ℂ} (hf : HasIntegralTaylorUnit f) :
    HasIntegralTaylorUnit f⁻¹ := by
  obtain ⟨af, f0, u, hu⟩ := hf
  have hne : f 0 ≠ 0 := by simp [f0]
  have ai : AnalyticAt ℂ f⁻¹ 0 := af.inv hne
  refine ⟨ai, by simp [f0], u⁻¹, ?_⟩
  have germ : f*f⁻¹ =ᶠ[𝓝 0] (1 : ℂ → ℂ) := by
    filter_upwards [af.continuousAt.eventually_ne hne] with z hz
    simp [hz]
  have hmul : taylorAtZero f * taylorAtZero f⁻¹ = 1 :=
    (taylorAtZero_mul af ai).symm.trans ((taylorAtZero_congr germ).trans taylorAtZero_one)
  have hu' : IsUnit (taylorAtZero f) := hu ▸ u.isUnit.map _
  apply hu'.mul_left_cancel
  rw [hmul, hu, ← map_mul]
  simp

private theorem integralTaylorUnit_pow {f : ℂ → ℂ} (hf : HasIntegralTaylorUnit f) (n : ℕ) :
    HasIntegralTaylorUnit (f^n) := by
  induction n with
  | zero => simpa using integralTaylorUnit_one
  | succ k ih => simpa [pow_succ] using integralTaylorUnit_mul ih hf

private theorem integralTaylorUnit_zpow {f : ℂ → ℂ} (hf : HasIntegralTaylorUnit f) (a : ℤ) :
    HasIntegralTaylorUnit (f^a) := by
  cases a with
  | ofNat n => simpa using integralTaylorUnit_pow hf n
  | negSucc n => simpa [zpow_negSucc] using integralTaylorUnit_inv (integralTaylorUnit_pow hf (n+1))

/-- The Taylor series of each dilated analytic Euler product is induced by
a unit with integral coefficients and has constant term one. -/
private theorem euler_dilated_integralTaylorUnit (d : ℕ) (hd : 0 < d) :
    HasIntegralTaylorUnit (fun q => eulerUnit (q ^ d)) := by
  let f := fun q : ℂ => eulerUnit (q ^ d)
  have f0 : f 0 = 1 := by simp [f, zero_pow hd.ne']
  have af : AnalyticAt ℂ f 0 := by
    have ae : AnalyticAt ℂ eulerUnit 0 :=
      ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
    have h : AnalyticAt ℂ eulerUnit ((0 : ℂ)^d) := by simpa [zero_pow hd.ne'] using ae
    exact h.comp (f := fun q : ℂ => q ^ d) (by fun_prop : AnalyticAt ℂ (fun q : ℂ => q ^ d) 0)
  choose a ha using euler_dilated_coeff_integral d hd
  let g : PowerSeries ℤ := PowerSeries.mk a
  have h0 : PowerSeries.constantCoeff g = 1 := by
    have h := ha 0
    have : (a 0 : ℂ) = 1 := by simpa [taylorAtZero, zero_pow hd.ne'] using h
    simpa [g, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (show a 0 = 1 by exact_mod_cast this)
  have ug : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (h0 ▸ isUnit_one)
  refine ⟨af, f0, ug.unit, ?_⟩
  rw [ug.unit_spec]
  ext n
  simpa [g, f] using (ha n).symm

/-- The actual complex Taylor series at the origin of the normalized eta
quotient is the image of a unit in ℤ⟦X⟧, including for negative exponents. -/
theorem etaUnitAtZero_integral_series (N : ℕ) (r : ℕ → ℤ) :
    ∃ u : (PowerSeries ℤ)ˣ, taylorAtZero (etaUnitAtZero N r) =
      PowerSeries.map (Int.castRingHom ℂ) u.val := by
  let φ (d : ℕ) := (fun q : ℂ => eulerUnit (q ^ d)) ^ r d
  have hp (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) : HasIntegralTaylorUnit (∏ d ∈ s, φ d) := by
    induction s using Finset.induction_on with
    | empty => simpa using integralTaylorUnit_one
    | insert d s hd ih =>
      rw [Finset.prod_insert hd]
      exact integralTaylorUnit_mul
        (integralTaylorUnit_zpow (euler_dilated_integralTaylorUnit d (hs d (by simp))) _)
        (ih (fun e he => hs e (by simp [he])))
  have he : etaUnitAtZero N r = ∏ d ∈ N.divisors, φ d := by
    funext q
    simp [etaUnitAtZero, φ]
  rw [he]
  exact (hp _ (fun d hd => Nat.pos_of_mem_divisors hd)).2.2

open UpperHalfPlane Function
open scoped MatrixGroups Manifold

/-- Remove the leading Fourier power before taking the ordinary q-expansion. -/
def normalizedEtaProduct (N : ℕ) (r : ℕ → ℤ) (b : ℤ) (z : ℍ) : ℂ :=
  etaProduct N r z / (Periodic.qParam 1 z) ^ b

/-- The normalized cusp function agrees with its analytic Euler product
on a whole neighbourhood of zero, including its limiting value. -/
theorem normalizedEtaProduct_germ_of_values (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (value : ∀ z : ℍ, normalizedEtaProduct N r b z = etaUnitAtZero N r (Periodic.qParam 1 z)) :
    cuspFunction 1 (normalizedEtaProduct N r b) =ᶠ[𝓝 0] etaUnitAtZero N r := by
  let f := normalizedEtaProduct N r b
  let E := etaUnitAtZero N r
  have off : cuspFunction 1 f =ᶠ[𝓝[≠] 0] E := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq₀ hq
    have hq0 : q ≠ 0 := hq₀
    have hz := Periodic.im_invQParam_pos_of_norm_lt_one (h := 1) zero_lt_one
      (mem_ball_zero_iff.mp hq) hq0
    let z : ℍ := ⟨Periodic.invQParam 1 q, hz⟩
    have hval : cuspFunction 1 f q = f z := by
      simpa [z, ofComplex_apply_of_im_pos hz] using!
        Periodic.cuspFunction_eq_of_ne_zero 1 (f ∘ ofComplex) hq0
    rw [hval, show f z = _ from value z]
    simp [E, z, Periodic.qParam_right_inv one_ne_zero hq0]
  have lim : Tendsto (cuspFunction 1 f) (𝓝[≠] 0) (𝓝 (E 0)) :=
    ((analyticAt_etaUnitAtZero N r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' off.symm
  have hzero : cuspFunction 1 f 0 = E 0 :=
    (Periodic.cuspFunction_zero_eq_limUnder_nhds_ne 1 (f ∘ ofComplex)).trans lim.limUnder_eq
  change cuspFunction 1 f =ᶠ[𝓝 0] E
  filter_upwards [eventually_nhdsWithin_iff.mp off] with q hq
  by_cases h : q = 0
  · simpa [h] using hzero
  · exact hq h

theorem analyticAt_normalizedEtaProduct (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (hb : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24*b) :
    AnalyticAt ℂ (cuspFunction 1 (normalizedEtaProduct N r b)) 0 := by
  apply (analyticAt_etaUnitAtZero N r).congr
  apply (normalizedEtaProduct_germ_of_values N r b ?_).symm
  intro z
  rw [normalizedEtaProduct, etaProduct_eq_leading_mul_unit N r b hb z]
  exact mul_div_cancel_left₀ _ (zpow_ne_zero b (Periodic.qParam_ne_zero _))

/-- A normalized eta quotient with analytic factor E has Taylor series E in the cusp coordinate. -/
theorem qExpansion_normalizedEtaProduct_of_values (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (value : ∀ z : ℍ, normalizedEtaProduct N r b z = etaUnitAtZero N r (Periodic.qParam 1 z)) :
    qExpansion 1 (normalizedEtaProduct N r b) = taylorAtZero (etaUnitAtZero N r) := by
  let f := normalizedEtaProduct N r b
  let E := etaUnitAtZero N r
  have germ := normalizedEtaProduct_germ_of_values N r b value
  calc
    qExpansion 1 f = taylorAtZero (cuspFunction 1 f) := by
      ext n
      simp [qExpansion_coeff, taylorAtZero]
    _ = taylorAtZero E := taylorAtZero_congr germ

/-- The standard q-expansion of the normalized analytic eta quotient is
the base change of an invertible integral power series with constant term one. -/
private theorem normalized_integral_of_values (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (value : ∀ z : ℍ, normalizedEtaProduct N r b z = etaUnitAtZero N r (Periodic.qParam 1 z)) :
    ∃ u : (PowerSeries ℤ)ˣ, PowerSeries.constantCoeff u.val = 1 ∧
      qExpansion 1 (normalizedEtaProduct N r b) = PowerSeries.map (Int.castRingHom ℂ) u.val := by
  obtain ⟨u, hu⟩ := etaUnitAtZero_integral_series N r
  have hc := congrArg (PowerSeries.coeff 0) hu
  have h0 : (1 : ℂ) = (u.val.coeff 0 : ℂ) := by
    simpa [taylorAtZero] using hc
  refine ⟨u, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact_mod_cast h0.symm
  · exact (qExpansion_normalizedEtaProduct_of_values N r b value).trans hu

/-- The normalized q-expansion has integer coefficients and constant term 1. -/
theorem normalizedEtaProduct_qExpansion_integral (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (hb : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * b) :
    ∃ u : (PowerSeries ℤ)ˣ, PowerSeries.constantCoeff u.val = 1 ∧
      qExpansion 1 (normalizedEtaProduct N r b) = PowerSeries.map (Int.castRingHom ℂ) u.val := by
  apply normalized_integral_of_values
  intro z
  rw [normalizedEtaProduct, etaProduct_eq_leading_mul_unit N r b hb z]
  exact mul_div_cancel_left₀ _ (zpow_ne_zero b (Periodic.qParam_ne_zero _))

/-- One eta quotient simultaneously realizes the prescribed pattern, defines
a nowhere-vanishing weight-zero modular function over ℂ, has the specified
order at every cusp and has integral normalized q-expansion at infinity. -/
theorem exists_integral_etaProduct_with_prescribed_pattern
    (N ℓ : ℕ) (hN : 0 < N) (hp : ℓ.Prime) (hℓ : 5 ≤ ℓ)
    (ε : ℕ → ZMod ℓ) (hε : ε N = 0) :
    ∃ (a : ℕ → ℤ) (b : ℤ) (u : (PowerSeries ℤ)ˣ),
      let r := fun d ↦ 24 * a d
      LigozatConditions N r ∧
      (∀ n, ((etaExponent N r n : ℤ) : ZMod ℓ) = ε (n.gcd N)) ∧
      MDiff (etaProduct N r) ∧ (∀ z : ℍ, etaProduct N r z ≠ 0) ∧
      (∀ g : SL(2,ℤ), g ∈ CongruenceSubgroup.Gamma0 N → ∀ z : ℍ,
        etaProduct N r (g • z) = etaProduct N r z) ∧
      (∀ z : ℍ, HasProd (fun n : ℕ ↦ (1 - (Periodic.qParam 1 z)^(n+1))^etaExponent N r (n+1))
          (normalizedEtaProduct N r b z)) ∧
      (∀ g : SL(2,ℤ), let W := gammaZeroCuspWidth N g
        let F := cuspFunction W (fun z : ℍ ↦ etaProduct N r (g • z))
        MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = etaCuspOrder W N a g) ∧
      PowerSeries.constantCoeff u.val = 1 ∧
      qExpansion 1 (normalizedEtaProduct N r b) = PowerSeries.map (Int.castRingHom ℂ) u.val := by
  obtain ⟨a,b,cond,pattern,holo,nz,inv,hprod,cusps⟩ :=
    exists_etaProduct_with_prescribed_pattern N ℓ hN hp hℓ ε hε
  let r := fun d ↦ 24 * a d
  obtain ⟨u,h1,hu⟩ := normalized_integral_of_values N r b
    (fun z => (hprod z).unique (etaEuler_hasProd N r z))
  exact ⟨a,b,u,cond,pattern,holo,nz,inv,hprod,cusps,h1,hu⟩

end OggCES.J0
