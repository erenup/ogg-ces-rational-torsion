import OggCES.ArchGlobalExpansion
import OggCES.CDTIntegralWeights
import OggCES.RationalCuspGerm
import OggCES.OrdinaryAnalyticBranches
import OggCES.EtaEulerCoordinates
import OggCES.BoundedGermCDT
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The integral cusp parameter λ/16 in width two and its compositional inverse. -/

section
noncomputable section

namespace OggCES.J0.CDTLambdaCoordinate

open PowerSeries UpperHalfPlane Filter Function
open scoped Topology MatrixGroups Manifold

/-- The exponents of the eta quotient at τ/2. -/
def exponents (d : ℕ) : ℤ := if d = 1 then 8 else if d = 2 then -24 else if d = 4 then 16 else 0

def coordinate (q : ℂ) : ℂ := q * etaUnitAtZero 4 exponents q

/-- The integral power series of the normalized lambda coordinate in q = exp(πiτ). -/
def forward : PowerSeries ℤ := X * EulerRoot.product fun i ↦ etaExponent 4 exponents (i+1)

@[simp] theorem forward_zero : forward.constantCoeff = 0 := by simp [forward]

@[simp] theorem forward_one : forward.coeff 1 = 1 := by
  change coeff (0+1) (X * _) = 1
  rw [mul_comm, coeff_succ_mul_X, coeff_zero_eq_constantCoeff_apply]
  simp

theorem forward_unit : IsUnit (forward.coeff 1) := by simp

def inverse : PowerSeries ℤ := forward.substInvOfIsUnit forward_unit

@[simp] theorem inverse_zero : inverse.constantCoeff = 0 := by simp [inverse]

@[simp] theorem inverse_one : inverse.coeff 1 = 1 := by
  rw [inverse, coeff_one_substInvOfIsUnit]
  simp

@[simp] theorem forward_inverse : forward.subst inverse = X :=
  subst_substInvOfIsUnit_right forward forward_zero forward_unit

@[simp] theorem inverse_forward : inverse.subst forward = X :=
  subst_substInvOfIsUnit_left forward forward_zero forward_unit

theorem analytic_coordinate : AnalyticAt ℂ coordinate 0 :=
  analyticAt_id.mul (analyticAt_etaUnitAtZero 4 exponents)

@[simp] theorem coordinate_zero : coordinate 0 = 0 := by simp [coordinate]

theorem taylor_coordinate : taylorAtZero coordinate = map (Int.castRingHom ℂ) forward := by
  change taylorAtZero (id * etaUnitAtZero 4 exponents) = _
  rw [taylorAtZero_mul analyticAt_id (analyticAt_etaUnitAtZero ..), PadicDisc.taylor_id,
    taylor_etaUnitAtZero_eq_eulerProduct, forward, map_mul, map_X]

theorem analyticAt_dslope_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (dslope g 0) 0 := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  have hd : DifferentiableOn ℂ g (Metric.ball 0 r) := fun z hz ↦
    (h hz).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr)).mpr hd).analyticAt
    (Metric.ball_mem_nhds 0 hr)

private theorem split_taylor {g f : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hf : AnalyticAt ℂ f 0)
    (f0 : f 0 = 0) :
    taylorAtZero (g ∘ f) = C (g 0) + taylorAtZero f * taylorAtZero (dslope g 0 ∘ f) := by
  let h := dslope g 0 ∘ f
  have ah : AnalyticAt ℂ h 0 := (show AnalyticAt ℂ (dslope g 0) (f 0) by rw [f0]; exact analyticAt_dslope_zero hg).comp hf
  have eqn : g ∘ f = (fun _ ↦ g 0) + f * h := by
    funext z
    have e := sub_smul_dslope g 0 (f z)
    change g (f z) = g 0 + f z * dslope g 0 (f z)
    simpa only [sub_zero, smul_eq_mul, ← e] using (add_sub_cancel (g 0) (g (f z))).symm
  rw [eqn, ← PadicDisc.taylor_const, ← taylorAtZero_mul hf ah]
  ext n
  simp only [taylorAtZero, coeff_mk, map_add,
    iteratedDeriv_add analyticAt_const.contDiffAt (hf.mul ah).contDiffAt, mul_add]

/-- Taylor composition at a zero of the inner analytic function agrees with
  ordinary formal substitution. -/
theorem taylor_comp {g f : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hf : AnalyticAt ℂ f 0)
    (f0 : f 0 = 0) :
    taylorAtZero (g ∘ f) = (taylorAtZero g).subst (taylorAtZero f) := by
  have z : (taylorAtZero f).constantCoeff = 0 := by
    simp [← coeff_zero_eq_constantCoeff_apply, taylorAtZero, f0]
  have ok := HasSubst.of_constantCoeff_zero' z
  have div (n : ℕ) : ∀ (u : ℂ → ℂ), AnalyticAt ℂ u 0 →
      X ^ n ∣ taylorAtZero (u ∘ f) - (taylorAtZero u).subst (taylorAtZero f) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u au
      have split := split_taylor au analyticAt_id (f := id) rfl
      simp only [comp_id,PadicDisc.taylor_id] at split
      rw [split_taylor au hf f0, split, subst_add ok, subst_C, subst_mul ok, subst_X ok]
      change X ^ (n+1) ∣ C (u 0) + _ * _ - (C (u 0) + _ * _)
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact mul_dvd_mul (X_dvd_iff.mpr z) (ih _ (analyticAt_dslope_zero au))
  apply sub_eq_zero.mp
  ext n
  simpa using (X_pow_dvd_iff.mp (div (n+1) g hg)) n (by omega)

theorem analytic_inverse :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧
      (h ∘ coordinate =ᶠ[𝓝 0] id) ∧ (coordinate ∘ h =ᶠ[𝓝 0] id) ∧
      taylorAtZero h = map (Int.castRingHom ℂ) inverse := by
  have d : deriv coordinate 0 = 1 := by
    change deriv (id * etaUnitAtZero 4 exponents) 0 = 1
    rw [deriv_mul differentiableAt_id (analyticAt_etaUnitAtZero ..).differentiableAt]
    simp
  let h := analytic_coordinate.hasStrictDerivAt.localInverse _ _ _ (by simp [d])
  have ah : AnalyticAt ℂ h 0 := by simpa [h] using analytic_coordinate.analyticAt_localInverse (by simp [d])
  have l : h ∘ coordinate =ᶠ[𝓝 0] id := analytic_coordinate.hasStrictDerivAt.eventually_left_inverse (by simp [d])
  have h0 : h 0 = 0 := by simpa using l.self_of_nhds
  have r : coordinate ∘ h =ᶠ[𝓝 0] id := by
    change ∀ᶠ t in 𝓝 (0 : ℂ), coordinate (h t) = t
    simpa only [coordinate_zero] using (HasStrictDerivAt.eventually_right_inverse (f := coordinate) (a := 0) analytic_coordinate.hasStrictDerivAt (by simp [d]))
  refine ⟨h,ah,h0,l,r,?_⟩
  have hi : HasSubst (taylorAtZero h) := HasSubst.of_constantCoeff_zero' (by
    simp [← coeff_zero_eq_constantCoeff_apply, taylorAtZero, h0])
  have ident := taylorAtZero_congr r
  rw [taylor_comp analytic_coordinate ah h0, PadicDisc.taylor_id, taylor_coordinate] at ident
  calc
    taylorAtZero h = X.subst (taylorAtZero h) := (subst_X hi).symm
    _ = PowerSeries.subst (taylorAtZero h)
          ((map (Int.castRingHom ℂ) inverse).subst (map (Int.castRingHom ℂ) forward)) := by
      have eqn := map_subst (h := Int.castRingHom ℂ) (HasSubst.of_constantCoeff_zero' forward_zero) inverse
      rw [inverse_forward] at eqn
      exact congrArg (PowerSeries.subst (taylorAtZero h)) ((map_X (Int.castRingHom ℂ)).symm.trans eqn)
    _ = map (Int.castRingHom ℂ) inverse := by
      have hf : HasSubst (map (Int.castRingHom ℂ) forward) := HasSubst.of_constantCoeff_zero' (by
        change constantCoeff (map (Int.castRingHom ℂ) forward) = 0
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, forward_zero, map_zero])
      rw [subst_comp_subst_apply hf hi, ident, X_subst]


/-- The two products in the product formula of Calegari, Dimitrov and Tang. -/
def plusUnit (q : ℂ) : ℂ := ∏' k : ℕ, (1 + q ^ (k+1))

def oddUnit (q : ℂ) : ℂ := ∏' k : ℕ, (1 + q ^ (2*k+1))

private theorem plus_mult {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ ↦ 1 + q ^ (k+1)) := by
  apply multipliable_one_add_of_summable
  simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

theorem euler_ne {q : ℂ} (hq : ‖q‖ < 1) : eulerUnit q ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun n : ℕ ↦ -q ^ (n+1))
  · intro i
    simp only [← sub_eq_add_neg, sub_ne_zero]
    intro e
    have small : ‖q ^ (i+1)‖ < 1 := by simpa using pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero i)
    simp [← e] at small
  · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

theorem euler_mul_plus {q : ℂ} (hq : ‖q‖ < 1) :
    eulerUnit q * plusUnit q = eulerUnit (q^2) := by
  unfold eulerUnit plusUnit
  rw [← (ModularForm.multipliable_one_sub_pow hq).tprod_mul (plus_mult hq)]
  apply tprod_congr
  intro k
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  ring

theorem odd_mul_even {q : ℂ} (hq : ‖q‖ < 1) :
    oddUnit q * plusUnit (q^2) = plusUnit q := by
  let f (k : ℕ) := 1 + q^(k+1)
  have ss : Summable fun k : ℕ ↦ ‖q^(k+1)‖ := by
    simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
  have he : Multipliable (fun k ↦ f (2*k)) :=
    multipliable_one_add_of_summable (ss.comp_injective (by intro i j h; change 2*i = 2*j at h; omega : Injective (fun k : ℕ ↦ 2*k)))
  have ho : Multipliable (fun k ↦ f (2*k+1)) :=
    multipliable_one_add_of_summable (ss.comp_injective (by intro i j h; change 2*i+1 = 2*j+1 at h; omega : Injective (fun k : ℕ ↦ 2*k+1)))
  have H := tprod_even_mul_odd he ho
  have ev : plusUnit (q^2) = ∏' k, f (2*k+1) := by
    unfold plusUnit
    apply tprod_congr
    intro k
    simp only [f, ←pow_mul]
    congr 2
  rw [ev]
  exact H

private theorem divisors_four : Nat.divisors 4 = {1,2,4} := by decide

/-- Equality with the product used for λ/16, throughout the open unit disk. -/
theorem product_formula {q : ℂ} (hq : ‖q‖ < 1) :
    coordinate q = q * (plusUnit (q^2) / oddUnit q)^8 := by
  have h2 : ‖q^2‖ < 1 := by simpa using pow_lt_one₀ (norm_nonneg _) hq (by decide : (2 : ℕ) ≠ 0)
  have h4 : ‖q^4‖ < 1 := by simpa using pow_lt_one₀ (norm_nonneg _) hq (by decide : (4 : ℕ) ≠ 0)
  have e1 := euler_mul_plus hq
  have e2 := euler_mul_plus h2
  rw [← pow_mul] at e2
  norm_num at e2
  have eo := odd_mul_even hq
  have n1 := euler_ne hq
  have n2 := euler_ne h2
  have n4 := euler_ne h4
  have p1 : plusUnit q ≠ 0 := by intro z; rw [z,mul_zero] at e1; exact n2 e1.symm
  have p2 : plusUnit (q^2) ≠ 0 := by intro z; rw [z,mul_zero] at e2; exact n4 e2.symm
  have no : oddUnit q ≠ 0 := by intro z; rw [z,zero_mul] at eo; exact p1 eo.symm
  have e : plusUnit (q^2) / oddUnit q =
      eulerUnit q * (eulerUnit (q^4))^2 / (eulerUnit (q^2))^3 := by
    calc
      _ = plusUnit (q^2)^2 / plusUnit q := by rw [← eo]; field_simp
      _ = _ := by rw [← e2, ← e1]; field_simp
  rw [e]
  unfold coordinate etaUnitAtZero
  rw [divisors_four]
  norm_num [exponents, div_pow, mul_pow, ← pow_mul, div_eq_mul_inv]
  left
  ring

/-- The actual width-two lambda product on the upper half plane. -/
def lambda (z : ℍ) : ℂ := 16 * Periodic.qParam 2 z *
    (plusUnit ((Periodic.qParam 2 z)^2) / oddUnit (Periodic.qParam 2 z))^8

theorem lambda_qParam (z : ℍ) : lambda z / 16 = coordinate (Periodic.qParam 2 z) := by
  have small : ‖Periodic.qParam 2 z‖ < 1 := by simpa using norm_qParam_lt_one 2 z
  rw [product_formula small]
  unfold lambda
  ring


/-- The eta-quotient expression in CDT (1.0.2) equals the same product at
each actual point of the upper half plane. -/
theorem lambda_eta (z : ℍ) :
    lambda z / 16 = (ModularForm.eta ((z:ℂ)/2) * (ModularForm.eta (2*(z:ℂ)))^2 /
      (ModularForm.eta z)^3)^8 := by
  let w : ℍ := ⟨(z:ℂ)/2, by simpa using half_pos z.im_pos⟩
  have wf : ∑ d ∈ Nat.divisors 4, (d:ℤ)*exponents d = 24*(1:ℤ) := by
    rw [divisors_four]; norm_num [exponents]
  have val := etaProduct_eq_leading_mul_unit 4 exponents 1 wf w
  have par : Periodic.qParam 1 (w:ℂ) = Periodic.qParam 2 (z:ℂ) := by
    unfold Periodic.qParam
    congr 1
    simp [w]
    ring
  simp only [zpow_one] at val
  rw [lambda_qParam,coordinate,← par,← val]
  unfold etaProduct
  rw [divisors_four]
  have e2 : 2*(w:ℂ) = z := by dsimp [w]; ring
  have e4 : 4*(w:ℂ) = 2*(z:ℂ) := by dsimp [w]; ring
  norm_num [exponents, e2, e4, div_pow, mul_pow, ← pow_mul, div_eq_mul_inv]
  simp only [w, div_eq_mul_inv, one_mul]
  ring

/-- The point 2τ/h converts the Fourier width h to the width of lambda. -/
def widthPoint {h : ℕ} (hh : 0 < h) (z : ℍ) : ℍ :=
  ⟨(2*(z:ℂ))/((h:ℝ):ℂ), by
    rw [Complex.div_ofReal_im]
    exact div_pos (by simpa [Complex.mul_im] using z.im_pos) (by exact_mod_cast hh)⟩

theorem lambda_width {h : ℕ} (hh : 0 < h) (z : ℍ) :
    lambda (widthPoint hh z) / 16 = coordinate (Periodic.qParam h z) := by
  rw [lambda_qParam]
  congr 1
  unfold Periodic.qParam
  congr 1
  simp only [widthPoint,Complex.ofReal_ofNat]
  ring

/-- Every integral Fourier expansion, with its given width h, admits an integral
expansion in the parameter λ(2τ/h)/16 on an actual cusp neighborhood. -/
theorem expansion_in_lambda {h : ℕ} (hh : 0 < h) {f : ℍ → ℂ} (a : ℕ → ℤ)
    (expan : TraceCongruence.Expansion h (fun n ↦ (a n : ℂ)) f) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧
      taylorAtZero V = map (Int.castRingHom ℂ) ((PowerSeries.mk a).subst inverse) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z : ℍ, ‖Periodic.qParam h z‖ < r →
        f z = V (lambda (widthPoint hh z) / 16) := by
  let A := map (Int.castRingHom ℂ) (PowerSeries.mk a)
  let z₀ : ℍ := ⟨Complex.I, by simp⟩
  let q := Periodic.qParam h z₀
  have sums (z : ℍ) : HasSum (fun n : ℕ ↦ A.coeff n * (Periodic.qParam h z)^n) (f z) := by
    simpa [A] using expan z
  have conv : ArchConvergence.Converges A := by
    refine ⟨‖q‖, norm_pos_iff.mpr (Periodic.qParam_ne_zero _), ?_⟩
    let _ : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
    change Summable (fun n : ℕ ↦ ‖A.coeff n‖ * ‖q‖^n)
    simpa [q] using (sums z₀).summable.norm
  obtain ⟨s,hs,an,vals⟩ := ArchConvergence.analytic_sum conv
  have at0 := an 0 (Metric.mem_ball_self hs)
  have tay : taylorAtZero (ArchConvergence.diskSum A) = A := by
    apply PadicDisc.taylor_of_eventual_sum at0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) hs)] with x hx
    exact vals x (mem_ball_zero_iff.mp hx)
  obtain ⟨v,av,v0,left,_,tv⟩ := analytic_inverse
  refine ⟨ArchConvergence.diskSum A ∘ v,(show AnalyticAt ℂ (ArchConvergence.diskSum A) (v 0) by rwa [v0]).comp av,?_,?_⟩
  · rw [taylor_comp at0 av v0, tay,tv]
    exact (map_subst (h := Int.castRingHom ℂ) (HasSubst.of_constantCoeff_zero' inverse_zero) (PowerSeries.mk a)).symm
  · obtain ⟨r,hr,incl⟩ := Metric.mem_nhds_iff.mp left
    refine ⟨r,hr,fun z hz ↦ ?_⟩
    have e := incl (mem_ball_zero_iff.mpr hz)
    change v (coordinate (Periodic.qParam h z)) = Periodic.qParam h z at e
    rw [lambda_width]
    change f z = ArchConvergence.diskSum A _
    rw [e]
    exact (sums z).tsum_eq.symm


/-- Conversely the actual integral lambda germ produces the original global
Fourier expansion of a holomorphic upper half-plane function, at the specified width. -/
theorem expansion_of_lambda {h : ℕ} (hh : 0 < h) {f : ℍ → ℂ} (hol : MDiff f)
    (V : ℂ → ℂ) (an : AnalyticAt ℂ V 0) (b : PowerSeries ℤ)
    (tv : taylorAtZero V = map (Int.castRingHom ℂ) b) (s : ℝ) (hs : 0 < s)
    (germ : ∀ z : ℍ, ‖Periodic.qParam h z‖ < s → f z = V (lambda (widthPoint hh z)/16)) :
    TraceCongruence.Expansion h (fun n ↦ (((coeff n (b.subst forward)) : ℤ) : ℂ)) f := by
  let U := V ∘ coordinate
  have au : AnalyticAt ℂ U 0 := (show AnalyticAt ℂ V (coordinate 0) by rwa [coordinate_zero]).comp analytic_coordinate
  have tu : taylorAtZero U = map (Int.castRingHom ℂ) (b.subst forward) := by
    change taylorAtZero (V ∘ coordinate) = _
    rw [taylor_comp an analytic_coordinate coordinate_zero,tv,taylor_coordinate]
    exact (map_subst (h := Int.castRingHom ℂ) (HasSubst.of_constantCoeff_zero' forward_zero) b).symm
  obtain ⟨r,hr,ana⟩ := Metric.mem_nhds_iff.mp au.eventually_analyticAt
  let R := min (min r s) 1
  have hR : 0 < R := lt_min (lt_min hr hs) one_pos
  have Rr : R ≤ r := (min_le_left ..).trans (min_le_left ..)
  have Rs : R ≤ s := (min_le_left ..).trans (min_le_right ..)
  have du : AnalyticOnNhd ℂ U (Metric.ball (0:ℂ) R) := fun _ ht ↦ ana (Metric.ball_subset_ball Rr ht)
  have hq : (0:ℝ) < R/2 := half_pos hR
  let q : ℂ := ((R/2 : ℝ) : ℂ)
  have nq : ‖q‖ = R/2 := by simp [q,abs_of_nonneg hR.le]
  have qR : ‖q‖ < R := by rw [nq]; linarith
  have q1 : ‖q‖ < 1 := qR.trans_le (min_le_right ..)
  have qnz : q ≠ 0 := norm_pos_iff.mp (nq ▸ hq)
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  let z₀ : ℍ := ⟨Periodic.invQParam h q, Periodic.im_invQParam_pos_of_norm_lt_one hh' q1 qnz⟩
  have eq₀ : Periodic.qParam h z₀ = q := Periodic.qParam_right_inv hh'.ne' qnz
  have inside : ‖Periodic.qParam h z₀‖ < R := eq₀ ▸ qR
  refine ArchConvergence.expansion_of_germ hh _ hol hR du ?_ z₀ inside ?_
  · intro z hz
    have sm := Complex.hasSum_taylorSeries_on_ball du.differentiableOn (mem_ball_zero_iff.mpr hz)
    apply sm.congr_fun
    intro n
    have c := congrArg (coeff n) tu
    simp only [taylorAtZero,coeff_mk,coeff_map,Int.coe_castRingHom] at c
    simp only [sub_zero,smul_eq_mul,← c,one_div]
    ring
  · have cont : ContinuousAt (fun t : ℂ ↦ ‖Periodic.qParam h t‖) (z₀:ℂ) := by unfold Periodic.qParam; fun_prop
    filter_upwards [cont.eventually_lt_const (inside.trans_le Rs),
      isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos] with t ht hp
    let z : ℍ := ⟨t,hp⟩
    have e := germ z ht
    rw [lambda_width] at e
    simpa only [comp_apply, ofComplex_apply_of_im_pos hp, U, z] using e

/-- The weight-zero integer CDT can equivalently use the normalized lambda
at the actual, possibly dilated, cusp, with the Fourier width retained. -/
theorem integerCDTAt_zero_iff_lambda : TraceCongruence.IntegerCDTAt 0 ↔
    ∀ (Γ : Subgroup SL(2,ℤ)), Γ.FiniteIndex → ∀ (w : SL(2,ℤ) → ℕ), (∀ g, 0 < w g) →
    ∀ (f : ℍ → ℂ), f ∈ TraceCongruence.weakForms Γ 0 w →
    ∀ (h : ℕ) (hh : 0 < h) (V : ℂ → ℂ), AnalyticAt ℂ V 0 →
    ∀ b : PowerSeries ℤ, taylorAtZero V = map (Int.castRingHom ℂ) b →
    ∀ s : ℝ, 0 < s → (∀ z : ℍ, ‖Periodic.qParam h z‖ < s →
      f z = V (lambda (widthPoint hh z)/16)) → f ∈ TraceCongruence.congruence 0 := by
  constructor
  · intro cdt Γ fin w hw f weak h hh V an b tv s hs germ
    exact cdt Γ fin w hw f weak h hh _ (expansion_of_lambda hh weak.1 V an b tv s hs germ)
  · intro cdt Γ fin w hw f weak h hh a expan
    obtain ⟨V,an,tv,r,hr,germ⟩ := expansion_in_lambda hh a expan
    exact cdt Γ fin w hw f weak h hh V an _ tv r hr germ

end OggCES.J0.CDTLambdaCoordinate
