import OggCES.LaurentDescent
import OggCES.AnalyticJ
import OggCES.JStabilizer
import OggCES.AlgebraicRootExpansion
import OggCES.EtaEulerCoordinates
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.LaurentSeries

/-! # The integral Fourier fraction of j and its dilations -/

section
noncomputable section

namespace OggCES.J0.JFourier

open Filter Function UpperHalfPlane ModularForm EisensteinSeries PowerSeries
open scoped Topology MatrixGroups Manifold

/-- Regular part of qj(q) over the integers. -/
def unitSeries : PowerSeries ℤ := IntegralFourier.e4^3 * EulerRoot.product (fun _ ↦ (-24:ℤ))

private theorem taylor_cusp {f : ℍ → ℂ} : taylorAtZero (cuspFunction 1 f) = qExpansion 1 f := by
  ext n
  simp [qExpansion_coeff,taylorAtZero]

theorem taylor_analyticJUnit : taylorAtZero analyticJUnit = map (Int.castRingHom ℂ) unitSeries := by
  let A := cuspFunction 1 E₄
  have hA := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  let B := etaUnitAtZero 1 (fun _ ↦ (-24:ℤ))
  have form : analyticJUnit = A^3 * B := by
    funext q
    simp [analyticJUnit,A,B,etaUnitAtZero,div_eq_mul_inv]
  have unit : taylorAtZero B = map (Int.castRingHom ℂ) (EulerRoot.product (fun _ ↦ (-24:ℤ))) := by
    have dd (i : ℕ) : (1:ℕ).divisors.filter (· ∣ i+1) = {1} := by
      ext j
      simp only [Nat.divisors_one,Finset.mem_filter,Finset.mem_singleton]
      exact ⟨And.left,fun hj ↦ ⟨hj, by rw [hj]; exact one_dvd _⟩⟩
    simpa only [B,etaExponent,dd,Finset.sum_singleton] using taylor_etaUnitAtZero_eq_eulerProduct 1 (fun _ ↦ (-24:ℤ))
  rw [form,taylorAtZero_mul (hA.pow 3) (analyticAt_etaUnitAtZero 1 _),RootExpansion.taylorAtZero_pow hA,
    unit,taylor_cusp,IntegralFourier.qExpansion_e4]
  simp [unitSeries]

@[simp] theorem unitSeries_constant : constantCoeff unitSeries = 1 := by
  have h := congrArg (coeff 0) taylor_analyticJUnit
  have h1 : ((constantCoeff unitSeries : ℤ):ℂ) = 1 := by simpa [taylorAtZero] using h.symm
  exact_mod_cast h1

private theorem taylor_id : taylorAtZero (id : ℂ → ℂ) = X := by
  ext n
  rcases n with _ | _ | n
  · simp [taylorAtZero]
  · simp [taylorAtZero,iteratedDeriv_one]
  · simp [taylorAtZero,iteratedDeriv_succ',PowerSeries.coeff_X]

private theorem taylor_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (f - g) = taylorAtZero f - taylorAtZero g := by
  ext n
  simp [taylorAtZero,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,mul_sub]

private theorem taylor_scalar (c : ℂ) {f : ℂ → ℂ} (_hf : AnalyticAt ℂ f 0) :
    taylorAtZero (c • f) = c • taylorAtZero f := by
  ext n
  simp [taylorAtZero,iteratedDeriv_const_smul_field,smul_eq_mul,mul_left_comm]

theorem series_relation :
    map (Int.castRingHom ℂ) unitSeries * (qExpansion 1 E₄^3 - qExpansion 1 E₆^2) =
      1728 * (X: PowerSeries ℂ) * qExpansion 1 E₄^3 := by
  let A := cuspFunction 1 E₄
  let B := cuspFunction 1 E₆
  have hA := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hB := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have e₀ : analyticJUnit * (A^3-B^2) =ᶠ[𝓝[≠] 0] (1728:ℂ) • ((id:ℂ → ℂ) * A^3) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with q h0 hq
    have hn : q ≠ 0 := h0
    have hz := Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one (mem_ball_zero_iff.mp hq) hn (h := 1)
    let z : ℍ := ⟨Periodic.invQParam 1 q,hz⟩
    have qz : Periodic.qParam 1 z = q := Periodic.qParam_right_inv one_ne_zero hn
    have va : A q = E₄ z := qz ▸ eq_cuspFunction z one_ne_zero (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
    have vb : B q = E₆ z := qz ▸ eq_cuspFunction z one_ne_zero (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)
    have vj := analyticJ_eq_unit_div_q z
    rw [qz] at vj
    have dj := discriminant_eq_E₄_cube_sub_E₆_sq z
    have nz := discriminant_ne_zero z
    change E₄ z ^ 3 / discriminant z = _ at vj
    change analyticJUnit q * (A q^3 - B q^2) = 1728*(q*A q^3)
    rw [va,vb]
    field_simp [nz,hn] at vj
    have de := (eq_div_iff (by norm_num : (1728:ℂ) ≠ 0)).mp dj
    linear_combination -(1728 : ℂ)*vj - analyticJUnit q * de
  have e : analyticJUnit * (A^3-B^2) =ᶠ[𝓝 0] (1728:ℂ) • ((id:ℂ → ℂ) * A^3) := ((analyticJUnit_analytic.mul ((hA.pow 3).sub (hB.pow 2))).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    ((analyticAt_const.smul (analyticAt_id.mul (hA.pow 3))).continuousAt)).mp e₀
  have eqn := taylorAtZero_congr e
  rw [taylorAtZero_mul analyticJUnit_analytic ((hA.pow 3).sub (hB.pow 2)),taylor_sub (hA.pow 3) (hB.pow 2),
    taylor_scalar _ (analyticAt_id.mul (hA.pow 3)),taylorAtZero_mul analyticAt_id (hA.pow 3),
    RootExpansion.taylorAtZero_pow hA,RootExpansion.taylorAtZero_pow hB,taylor_id,taylor_analyticJUnit] at eqn
  simpa [A,B,taylor_cusp,Algebra.smul_def,mul_assoc,map_ofNat] using eqn

/-- The integral fraction defined using E₄ and E₆ is q⁻¹ times the
integer Taylor series of the analytic unit qj. -/
theorem integral_fraction :
    IntegralFourier.j = algebraMap _ IntegralFourier.K unitSeries / algebraMap (PowerSeries ℤ) IntegralFourier.K X := by
  apply (IntegralFourier.specialize ℂ).injective
  rw [IntegralFourier.specialize_j_complex,map_div₀,IntegralFourier.specialize_series,
    IntegralFourier.specialize_series,PowerSeries.map_X]
  let a := qExpansion 1 E₄
  let b := qExpansion 1 E₆
  let i := algebraMap (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
  have hi := IsFractionRing.injective (PowerSeries ℂ) (FractionRing (PowerSeries ℂ))
  have one : coeff 0 a = 1 := E_qExpansion_coeff_zero _ ⟨2,rfl⟩
  have nonzero : a^3-b^2 ≠ 0 := by
    intro e
    have eR : (1728:PowerSeries ℂ)*X*a^3 = map (Int.castRingHom ℂ) unitSeries * (a^3-b^2) := series_relation.symm
    have h0 : (1728:PowerSeries ℂ)*X*a^3 = 0 := by simpa only [e,mul_zero] using eR
    have ha : a ≠ 0 := fun h ↦ one_ne_zero ((one ▸ congrArg (coeff 0) h).trans (map_zero _))
    have hn : (1728:PowerSeries ℂ) ≠ 0 := fun eq ↦ by
      have h := congrArg constantCoeff eq
      norm_num [map_ofNat] at h
    exact (mul_ne_zero (mul_ne_zero hn X_ne_zero) (pow_ne_zero _ ha)) h0
  apply (div_eq_div_iff ((map_ne_zero_iff _ hi).mpr nonzero) ((map_ne_zero_iff _ hi).mpr X_ne_zero)).mpr
  have h := congrArg i series_relation.symm
  simp only [map_mul,map_ofNat] at h
  convert h using 1
  ring

/-- The specialization into the usual Laurent-series field. -/
def asLaurent (k : Type*) [Field k] [CharZero k] : IntegralFourier.K →+* LaurentSeries k :=
  (IsFractionRing.lift (g := HahnSeries.ofPowerSeries ℤ k) HahnSeries.ofPowerSeries_injective).comp
    (IntegralFourier.specialize k)

theorem dilated_fraction (d : ℕ) (hd : d ≠ 0) :
    IntegralFourier.substitute d hd IntegralFourier.j =
    algebraMap _ IntegralFourier.K (expand d hd unitSeries) / algebraMap (PowerSeries ℤ) IntegralFourier.K (X^d) := by
  rw [integral_fraction,map_div₀,IntegralFourier.substitute_series,IntegralFourier.substitute_series,expand_X]

/-- Over ℚ or ℂ this is the Laurent expansion with one leading power q⁻ᵈ. -/
theorem asLaurent_dilated (k : Type*) [Field k] [CharZero k] (d : ℕ) (hd : d ≠ 0) :
    asLaurent k (IntegralFourier.substitute d hd IntegralFourier.j) =
      (HahnSeries.ofPowerSeries ℤ k) (map (Int.castRingHom k) (expand d hd unitSeries)) /
        ((HahnSeries.ofPowerSeries ℤ k) (X:PowerSeries k))^d := by
  rw [dilated_fraction, asLaurent,RingHom.comp_apply,map_div₀,IntegralFourier.specialize_series,
    IntegralFourier.specialize_series,map_div₀,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap,
    map_pow,PowerSeries.map_X,map_pow]

/-- Extending the rational Laurent series to ℂ agrees with the complex
specialization of the same integral Fourier fraction, coefficient by coefficient. -/
theorem complexify_asLaurent (f : IntegralFourier.K) :
    LaurentDescent.complexify (asLaurent ℚ f) = asLaurent ℂ f := by
  have series (a : PowerSeries ℤ) : LaurentDescent.complexify
      ((map (Int.castRingHom ℚ) a : PowerSeries ℚ) : LaurentSeries ℚ) =
      ((map (Int.castRingHom ℂ) a : PowerSeries ℂ) : LaurentSeries ℂ) := by
    ext i
    rw [LaurentDescent.coeff_complexify,PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs <;> simp
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) f
  simp only [asLaurent,RingHom.comp_apply,map_div₀,IntegralFourier.specialize_series,IsFractionRing.lift_algebraMap]
  exact congrArg₂ (· / ·) (series a) (series b)

/-- Every Laurent coefficient is explicit. Below −d it is zero, and
beyond −d only exponents divisible by d occur. -/
theorem coeff_asLaurent_dilated (k : Type*) [Field k] [CharZero k] (d : ℕ) (hd : d ≠ 0) (i : ℤ) :
    (asLaurent k (IntegralFourier.substitute d hd IntegralFourier.j)).coeff i =
      if i + d < 0 then 0 else if d ∣ (i+d).natAbs then (unitSeries.coeff ((i+d).natAbs/d) : k) else 0 := by
  rw [asLaurent_dilated, HahnSeries.ofPowerSeries_X,← RatFunc.single_one_eq_pow,div_eq_mul_inv,HahnSeries.inv_single,
    inv_one,HahnSeries.coeff_mul_single,mul_one,sub_neg_eq_add]
  change (((map (Int.castRingHom k) (expand d hd unitSeries) : PowerSeries k) : LaurentSeries k).coeff (i+d)) = _
  simp only [PowerSeries.coeff_coe,coeff_map,coeff_expand]
  split_ifs <;> simp_all

@[simp] theorem leading_coeff_dilated (k : Type*) [Field k] [CharZero k] (d : ℕ) (hd : d ≠ 0) :
    (asLaurent k (IntegralFourier.substitute d hd IntegralFourier.j)).coeff (-(d:ℤ)) = 1 := by
  simp [coeff_asLaurent_dilated]

private theorem euler_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : eulerUnit q ≠ 0 := by
  by_cases h0 : q = 0
  · simp [h0]
  let z := Periodic.invQParam 1 q
  have hz : 0 < z.im := Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hq h0
  have e : Periodic.qParam 1 z = q := Periodic.qParam_right_inv one_ne_zero h0
  simpa only [eulerUnit,ModularForm.eta_q,e] using ModularForm.eta_tprod_ne_zero hz

private theorem unit_diff : DifferentiableOn ℂ analyticJUnit (Metric.ball 0 1) := by
  have a := UpperHalfPlane.differentiableOn_cuspFunction_ball (h := 1) zero_lt_one
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
    (ModularFormClass.holo E₄) (ModularFormClass.bdd_at_infty E₄)
  exact (a.pow 3).div (ModularForm.differentiableOn_tprod_one_sub_pow.pow 24)
    (fun q hq ↦ pow_ne_zero _ (euler_ne_zero (mem_ball_zero_iff.mp hq)))

/-- The Laurent series sums to the analytic j(dz) for every z in the upper
half-plane. The coefficient of the lowest power q⁻ᵈ is one. -/
theorem hasSum_dilated (d : ℕ) (hd : 0 < d) (z : ℍ) :
    let q := Periodic.qParam 1 z
    HasSum (fun n : ℕ ↦ ((unitSeries.coeff n : ℤ):ℂ) * (q^d)^n / q^d)
      (analyticJ (dilatePoint d hd z)) := by
  let q := Periodic.qParam 1 z
  have qz : Periodic.qParam 1 (dilatePoint d hd z) = q^d := by
    simp only [Periodic.qParam,dilatePoint,q,Complex.ofReal_one,div_one,← Complex.exp_nat_mul]
    congr 1
    ring
  have hq : q^d ∈ Metric.ball (0:ℂ) 1 := by
    rw [← qz,mem_ball_zero_iff]
    exact Periodic.norm_qParam_lt_one zero_lt_one (dilatePoint d hd z).im_pos
  have hs := Complex.hasSum_taylorSeries_on_ball unit_diff hq
  have expansion : HasSum (fun n : ℕ ↦ ((unitSeries.coeff n : ℤ):ℂ) * (q^d)^n) (analyticJUnit (q^d)) := by
    apply hs.congr_fun
    intro n
    have hc := congrArg (coeff n) taylor_analyticJUnit
    simp only [taylorAtZero,coeff_mk,coeff_map,Int.coe_castRingHom,one_div] at hc
    rw [← hc]
    simp only [sub_zero,smul_eq_mul]
    ring
  rw [analyticJ_eq_unit_div_q,qz]
  exact expansion.div_const _

/-- The evaluated formal Laurent series itself, summed over its integer
indices, agrees with the analytic modular function on the upper half-plane. -/
theorem hasSum_laurentSeries (d : ℕ) (hd : 0 < d) (z : ℍ) :
    let L := asLaurent ℂ (IntegralFourier.substitute d hd.ne' IntegralFourier.j)
    HasSum (fun i : ℤ ↦ L.coeff i * (Periodic.qParam 1 z)^i) (analyticJ (dilatePoint d hd z)) := by
  let L := asLaurent ℂ (IntegralFourier.substitute d hd.ne' IntegralFourier.j)
  let q := Periodic.qParam 1 z
  let e := fun n : ℕ ↦ (d:ℤ)*n - d
  have inj : Injective e := by
    intro x y h
    change (d:ℤ)*x - d = d*y - d at h
    have hxy := mul_left_cancel₀ (show (d:ℤ) ≠ 0 by exact_mod_cast hd.ne') (sub_left_inj.mp h)
    exact_mod_cast hxy
  apply (inj.hasSum_iff _).mp
  · apply (hasSum_dilated d hd z).congr_fun
    intro n
    have h : (e n + d).natAbs = d*n := by simp [e,Int.natAbs_mul]
    have hpos : 0 ≤ e n + d := by
      simp only [e,sub_add_cancel]
      positivity
    have coef : L.coeff (e n) = (unitSeries.coeff n : ℂ) := by
      rw [coeff_asLaurent_dilated,if_neg hpos.not_gt,h,if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ hd]
    change L.coeff (e n) * q^(e n) = _
    rw [coef, show e n = (d:ℤ)*n - d from rfl, zpow_sub₀ (Periodic.qParam_ne_zero _) , zpow_mul]
    simp [div_eq_mul_inv,mul_assoc]
  · intro i hi
    have hz : L.coeff i = 0 := by
      rw [coeff_asLaurent_dilated]
      split_ifs with h div
      · rfl
      · exfalso
        apply hi
        obtain ⟨t,ht⟩ := div
        refine ⟨t,?_⟩
        have he : (i+d).natAbs = d*t := ht
        have him : ((i+d).natAbs : ℤ) = i+d := Int.natAbs_of_nonneg (le_of_not_gt h)
        change (d:ℤ)*t - d = i
        rw [he] at him
        push_cast at him
        omega
      · rfl
    change L.coeff i * q^i = 0
    rw [hz,zero_mul]

/-- A power series converging to f everywhere on the complex unit disk gives its
analytic expansion throughout that disk. -/
theorem hasFPowerSeriesOnBall_of_disk_sum {f : ℂ → ℂ} {c : PowerSeries ℂ}
    (h : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ c.coeff n*q^n) (f q)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ c.coeff n)) 0 1 := by
  let S := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ c.coeff n)
  change HasFPowerSeriesOnBall f S 0 1
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    · lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [S,norm_mul,mul_comm,mul_left_comm,mul_assoc] using
        (h (r:ℂ) (by simpa using hr)).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff] at hy
    simpa [S,mul_comm] using h y hy

/-- Uniqueness of ordinary Taylor coefficients from convergence on the open
unit disk. The coefficient is expressed in the project's power-series convention. -/
theorem taylorAtZero_eq_of_disk_sum {f : ℂ → ℂ} {c : PowerSeries ℂ}
    (h : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ c.coeff n*q^n) (f q)) :
    taylorAtZero f = c := by
  let S := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ c.coeff n)
  have P : HasFPowerSeriesOnBall f S 0 1 := hasFPowerSeriesOnBall_of_disk_sum h
  have eqn := P.hasFPowerSeriesAt.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries P.hasFPowerSeriesAt
  ext n
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) eqn
  simpa only [S, FormalMultilinearSeries.coeff_ofScalars,taylorAtZero,coeff_mk,div_eq_mul_inv,one_mul,mul_one,mul_comm]
    using hc

/-- The Taylor series of the regular factor qᵈj(dz) is the coefficientwise
complex specialization of U(Xᵈ). -/
theorem taylor_dilatedJUnit (d : ℕ) (hd : d ≠ 0) :
    taylorAtZero (fun q : ℂ ↦ analyticJUnit (q^d)) =
      map (Int.castRingHom ℂ) (expand d hd unitSeries) := by
  apply taylorAtZero_eq_of_disk_sum
  intro q hq
  have hqd : q^d ∈ Metric.ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hd
  have hU := Complex.hasSum_taylorSeries_on_ball unit_diff hqd
  have inj : Injective (fun n : ℕ ↦ d*n) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) e
  apply (inj.hasSum_iff _).mp
  · apply hU.congr_fun
    intro n
    have hc := congrArg (coeff n) taylor_analyticJUnit
    simp only [coeff_map,coeff_mk,taylorAtZero,Int.coe_castRingHom,one_div] at hc
    simp only [Function.comp_apply,coeff_map,Int.coe_castRingHom,coeff_expand_mul,← hc,pow_mul,sub_zero,smul_eq_mul]
    ring
  · intro n hn
    have nd : ¬d ∣ n := fun ⟨t,h⟩ ↦ hn ⟨t,h.symm⟩
    simp [coeff_expand_of_not_dvd _ _ _ nd]

end OggCES.J0.JFourier
