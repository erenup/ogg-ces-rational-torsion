module

public import OggCES.DeltaProduct
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.ModularForms.QExpansion

/-! # Euler products of the actual complex eta quotients

Reindexing the convergent product for each dilated Dedekind eta function
gives the divisor-sum exponent at each positive index. -/

@[expose] public section

noncomputable section

namespace OggCES.J0

open UpperHalfPlane Function
open scoped BigOperators Real

local notation "𝕢" => Periodic.qParam

/-- The Euler product with constant term one occurring in Dedekind eta. -/
def eulerUnit (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

private theorem qParam_dilate (h : ℝ) (d : ℕ) (z : ℂ) :
    𝕢 h ((d : ℂ) * z) = (𝕢 h z) ^ d := by
  unfold Periodic.qParam
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

private theorem qParam_twentyFour (z : ℂ) : (𝕢 24 z) ^ 24 = 𝕢 1 z := by
  unfold Periodic.qParam
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem dilate_im_pos (d : ℕ) (hd : 0 < d) (z : ℍ) : 0 < ((d : ℂ) * z).im := by
  simpa [Complex.mul_im] using mul_pos (show (0 : ℝ) < d by exact_mod_cast hd) z.im_pos

private theorem dilated_factor_hasProd (d : ℕ) (hd : 0 < d) (r : ℤ) (z : ℍ) :
    HasProd (fun n : ℕ ↦ if d ∣ n + 1 then (1 - (𝕢 1 z) ^ (n + 1)) ^ r else 1)
      (eulerUnit ((𝕢 1 z) ^ d) ^ r) := by
  let j (k : ℕ) := d * (k + 1) - 1
  have js (k : ℕ) : j k + 1 = d * (k + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hd (Nat.succ_pos k))
  have ji : Injective j := by
    intro a b h
    have he : d * (a+1) = d * (b+1) := by rw [← js, ← js, h]
    have := Nat.eq_of_mul_eq_mul_left hd he
    omega
  apply (ji.hasProd_iff _).1
  · let q := (𝕢 1 z) ^ d
    have hw := dilate_im_pos d hd z
    have hq : ‖q‖ < 1 := by
      simpa [q, ← qParam_dilate] using norm_qParam_lt_one 1 (⟨d*z, hw⟩ : ℍ)
    have nz : eulerUnit q ≠ 0 := by
      simpa only [eulerUnit, q, ModularForm.eta_q, qParam_dilate] using
        ModularForm.eta_tprod_ne_zero hw
    have hbase : HasProd (fun k : ℕ ↦ 1 - q ^ (k + 1)) (eulerUnit q) :=
      (ModularForm.multipliable_one_sub_pow hq).hasProd
    have hpow : HasProd (fun k : ℕ ↦ (1 - q ^ (k + 1)) ^ r) (eulerUnit q ^ r) := by
      cases r with
      | ofNat k => simpa using hbase.pow k
      | negSucc k =>
        simpa only [zpow_negSucc] using ((hbase.pow (k + 1)).inv₀ (pow_ne_zero _ nz))
    apply hpow.congr_fun
    intro k
    simp [js, q, pow_mul]
  · intro n hn
    have hdiv : ¬ d ∣ n + 1 := by
      rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k =>
        apply hn
        exact ⟨k, by have := js k; omega⟩
    simp [hdiv]

theorem zpow_sum_eq_prod {α : Type*} (s : Finset α) (f : α → ℤ) (c : ℂ)
    (hc : c ≠ 0) : c ^ (∑ i ∈ s, f i) = ∏ i ∈ s, c ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, zpow_add₀ hc, ih]

/-- After grouping the factors whose Fourier indices coincide, the exponent
at index m is the sum of r(d) over d dividing both N and m. -/
theorem etaEuler_hasProd (N : ℕ) (r : ℕ → ℤ) (z : ℍ) :
    HasProd (fun n : ℕ ↦ (1 - (𝕢 1 z) ^ (n + 1)) ^ etaExponent N r (n + 1))
      (∏ d ∈ N.divisors, eulerUnit ((𝕢 1 z) ^ d) ^ r d) := by
  apply (hasProd_prod (fun d (hd : d ∈ N.divisors) ↦
    dilated_factor_hasProd d (Nat.pos_of_mem_divisors hd) (r d) z)).congr_fun
  intro n
  have hne : 1 - (𝕢 1 z) ^ (n + 1) ≠ 0 := ModularForm.one_sub_eta_q_ne_zero n z.im_pos
  simp [etaExponent, zpow_sum_eq_prod _ _ _ hne, Finset.prod_filter]

/-- The analytic factor left after separating the leading power of q. -/
def etaUnitAtZero (N : ℕ) (r : ℕ → ℤ) (q : ℂ) : ℂ :=
  ∏ d ∈ N.divisors, eulerUnit (q ^ d) ^ r d

/-- The Fourier expansion in the local parameter q, before combining the
Euler factors. The weighted sum condition gives the integral order b. -/
theorem etaProduct_eq_leading_mul_unit (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (hb : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * b) (z : ℍ) :
    etaProduct N r z = (𝕢 1 z) ^ b * etaUnitAtZero N r (𝕢 1 z) := by
  have h (d : ℕ) : ModularForm.eta ((d : ℂ) * z) ^ r d =
      (𝕢 24 z) ^ ((d : ℤ) * r d) * eulerUnit ((𝕢 1 z) ^ d) ^ r d := by
    simp only [ModularForm.eta, ModularForm.eta_q, qParam_dilate, mul_zpow, eulerUnit,
      zpow_mul, zpow_natCast]
  simp only [etaProduct, h, Finset.prod_mul_distrib, etaUnitAtZero]
  rw [← zpow_sum_eq_prod _ _ _ (Periodic.qParam_ne_zero _), hb, zpow_mul]
  norm_cast
  rw [qParam_twentyFour]

/-- Normalizing by the leading q-power gives an actual convergent Euler
product with the divisor-sum exponents of the arithmetic construction. -/
theorem etaProduct_normalized_hasProd (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (hb : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * b) (z : ℍ) :
    HasProd (fun n : ℕ ↦ (1 - (𝕢 1 z) ^ (n + 1)) ^ etaExponent N r (n + 1))
      (etaProduct N r z / (𝕢 1 z) ^ b) := by
  rw [etaProduct_eq_leading_mul_unit N r b hb z, mul_div_cancel_left₀ _
    (zpow_ne_zero _ (Periodic.qParam_ne_zero _))]
  exact etaEuler_hasProd N r z

@[simp] theorem eulerUnit_zero : eulerUnit 0 = 1 := by
  simp [eulerUnit]

@[simp] theorem etaUnitAtZero_zero (N : ℕ) (r : ℕ → ℤ) : etaUnitAtZero N r 0 = 1 := by
  apply Finset.prod_eq_one
  intro d hd
  simp [zero_pow (Nat.pos_of_mem_divisors hd).ne']

theorem analyticAt_etaUnitAtZero (N : ℕ) (r : ℕ → ℤ) : AnalyticAt ℂ (etaUnitAtZero N r) 0 := by
  have hE : AnalyticAt ℂ eulerUnit 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
  apply Finset.analyticAt_fun_prod
  intro d hd
  have hd0 : (0 : ℂ) ^ d = 0 := zero_pow (Nat.pos_of_mem_divisors hd).ne'
  have hEd : AnalyticAt ℂ eulerUnit ((0 : ℂ) ^ d) := by simpa only [hd0] using hE
  exact (hEd.comp (f := fun q : ℂ ↦ q ^ d) (by fun_prop : AnalyticAt ℂ (fun q : ℂ ↦ q ^ d) 0)).fun_zpow (by simp [hd0])

open Filter
open scoped Topology

/-- The complex eta quotient has a meromorphic germ at the infinity cusp.
Its order in the parameter q is exactly the weighted exponent sum divided by 24. -/
theorem etaProduct_order_infty (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (hb : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * b) :
    MeromorphicAt (cuspFunction 1 (etaProduct N r)) 0 ∧
      meromorphicOrderAt (cuspFunction 1 (etaProduct N r)) 0 = b := by
  have analytic := analyticAt_etaUnitAtZero N r
  have germ : ∀ᶠ q : ℂ in 𝓝[≠] 0,
      cuspFunction 1 (etaProduct N r) q = (q - 0) ^ b • etaUnitAtZero N r q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq₀ hq
    have hq0 : q ≠ 0 := hq₀
    have hz := Periodic.im_invQParam_pos_of_norm_lt_one (h := 1) zero_lt_one
      (mem_ball_zero_iff.mp hq) hq0
    let z : ℍ := ⟨Periodic.invQParam 1 q, hz⟩
    have hval : cuspFunction 1 (etaProduct N r) q = etaProduct N r z := by
      simpa [z, ofComplex_apply_of_im_pos hz] using!
        Periodic.cuspFunction_eq_of_ne_zero 1 (etaProduct N r ∘ ofComplex) hq0
    rw [hval, etaProduct_eq_leading_mul_unit N r b hb z]
    simp [z, Periodic.qParam_right_inv one_ne_zero hq0]
  have hmer := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
    ⟨b, etaUnitAtZero N r, analytic, germ⟩
  exact ⟨hmer, (meromorphicOrderAt_eq_int_iff hmer).mpr
    ⟨_, analytic, by simp, germ⟩⟩

end OggCES.J0
