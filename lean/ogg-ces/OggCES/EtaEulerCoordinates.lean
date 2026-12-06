import OggCES.EtaCoefficients
import OggCES.EulerRoot

/-! # Euler coordinates of the normalized eta quotient

The coefficientwise limit of each sequence of dilated Euler polynomials can
be computed analytically and formally. This identifies the Taylor series
for a single dilation, and then for arbitrary signed powers and products.
-/

section
noncomputable section

namespace OggCES.J0

open Filter Function PowerSeries
open scoped Topology PowerSeries.WithPiTopology

private def dilationPattern (d i : ℕ) : ℤ := if d ∣ i+1 then 1 else 0

private theorem dilated_formal_hasProd (d : ℕ) (hd : 0 < d) :
    HasProd (fun k : ℕ ↦ (1 - X^(d*(k+1)) : PowerSeries ℤ))
      (EulerRoot.product (dilationPattern d)) := by
  let j (k : ℕ) := d * (k + 1) - 1
  have js (k : ℕ) : j k + 1 = d * (k + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hd (Nat.succ_pos k))
  have ji : Injective j := by
    intro a b h
    have he : d*(a+1) = d*(b+1) := by rw [← js, ← js, h]
    have := Nat.eq_of_mul_eq_mul_left hd he
    omega
  let F (i : ℕ) := EulerRoot.factor i (dilationPattern d i)
  have hf : HasProd F (EulerRoot.product (dilationPattern d)) := EulerRoot.hasProd_factor _
  have h : HasProd (F ∘ j) _ := (ji.hasProd_iff (fun n hn => ?_)).2 hf
  · apply h.congr_fun
    intro k
    have one : dilationPattern d (j k) = 1 := by simp [dilationPattern, js]
    simpa [F, Function.comp_apply, one, js] using
      ((EulerRoot.factor_nat (R := ℤ) (j k) 1).symm)
  · have hdiv : ¬ d ∣ n+1 := by
      rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k =>
        exact hn ⟨k, by have := js k; omega⟩
    simp [F, dilationPattern, hdiv]

private theorem taylor_dilated (d : ℕ) (hd : 0 < d) :
    taylorAtZero (fun q => eulerUnit (q ^ d)) =
      PowerSeries.map (Int.castRingHom ℂ) (EulerRoot.product (dilationPattern d)) := by
  ext n
  have h := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ..).mp
    (dilated_formal_hasProd d hd) n
  have hc : Continuous (fun z : ℤ ↦ (z : ℂ)) := continuous_of_discreteTopology
  have formal : Tendsto (fun s ↦ ((partialEuler d s).coeff n : ℂ)) atTop
      (𝓝 (((EulerRoot.product (dilationPattern d)).coeff n : ℤ) : ℂ)) := by
    apply (hc.continuousAt.tendsto.comp h).congr' (.of_forall fun s ↦ ?_)
    have eqp : ((partialEuler d s) : PowerSeries ℤ) = ∏ k ∈ s, (1 - X^(d*(k+1))) := by
      change Polynomial.coeToPowerSeries.ringHom (∏ k ∈ s, (1 - Polynomial.X^(d*(k+1)))) = _
      simp only [map_prod, map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X]
    exact congrArg ((↑) : ℤ → ℂ) (by simpa only [Polynomial.coeff_coe] using
      (congrArg (coeff n) eqp).symm)
  simpa using tendsto_nhds_unique (tendsto_partialEuler_coeff d hd n) formal

private def MatchesEuler (f : ℂ → ℂ) (e : ℕ → ℤ) : Prop :=
  AnalyticAt ℂ f 0 ∧ f 0 = 1 ∧ taylorAtZero f = PowerSeries.map (Int.castRingHom ℂ) (EulerRoot.product e)

private theorem matches_one : MatchesEuler 1 0 := by
  refine ⟨analyticAt_const, rfl, ?_⟩
  simpa [Pi.zero_def] using taylorAtZero_one

private theorem matches_mul {f g : ℂ → ℂ} {a b : ℕ → ℤ}
    (hf : MatchesEuler f a) (hg : MatchesEuler g b) : MatchesEuler (f*g) (a+b) := by
  refine ⟨hf.1.mul hg.1, by simp [hf.2.1, hg.2.1], ?_⟩
  rw [taylorAtZero_mul hf.1 hg.1, hf.2.2, hg.2.2, ← map_mul, Pi.add_def, EulerRoot.product_add]

private theorem matches_inv {f : ℂ → ℂ} {a : ℕ → ℤ}
    (hf : MatchesEuler f a) : MatchesEuler f⁻¹ (-a) := by
  have hne : f 0 ≠ 0 := by simp [hf.2.1]
  have ha : AnalyticAt ℂ f⁻¹ 0 := hf.1.inv hne
  have germ : f*f⁻¹ =ᶠ[𝓝 0] 1 := by
    filter_upwards [hf.1.continuousAt.eventually_ne hne] with z hz
    simp [hz]
  have hprod : EulerRoot.product a * EulerRoot.product (-a) = 1 := by
    rw [← EulerRoot.product_add]
    simp
  have hu : IsUnit (EulerRoot.product a) := isUnit_iff_constantCoeff.mpr (by simp)
  refine ⟨ha, by simp [hf.2.1], ?_⟩
  apply (hu.map (PowerSeries.map (Int.castRingHom ℂ))).mul_left_cancel
  rw [← hf.2.2, ← taylorAtZero_mul hf.1 ha, taylorAtZero_congr germ, taylorAtZero_one,
    hf.2.2, ← map_mul, hprod, map_one]

private theorem matches_pow {f : ℂ → ℂ} {a : ℕ → ℤ} (hf : MatchesEuler f a) (m : ℕ) :
    MatchesEuler (f^m) (m • a) := by
  induction m with
  | zero => simpa using matches_one
  | succ m ih => simpa only [pow_succ, succ_nsmul] using matches_mul ih hf

private theorem matches_zpow {f : ℂ → ℂ} {a : ℕ → ℤ} (hf : MatchesEuler f a) (z : ℤ) :
    MatchesEuler (f^z) (z • a) := by
  cases z with
  | ofNat m => simpa using matches_pow hf m
  | negSucc m => simpa only [zpow_negSucc, negSucc_zsmul] using matches_inv (matches_pow hf (m+1))

/-- Integral Euler coordinates add under finite products with signed exponents.
The product is a regular germ with constant coefficient one. -/
theorem signed_euler_product_germ {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (e : ι → ℕ → ℤ) (m : ι → ℤ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (f i) 0 ∧ f i 0 = 1 ∧
      taylorAtZero (f i) = PowerSeries.map (Int.castRingHom ℂ) (EulerRoot.product (e i))) :
    AnalyticAt ℂ (∏ i ∈ s, (f i)^(m i)) 0 ∧ (∏ i ∈ s, (f i)^(m i)) 0 = 1 ∧
      taylorAtZero (∏ i ∈ s, (f i)^(m i)) =
        PowerSeries.map (Int.castRingHom ℂ) (EulerRoot.product (∑ i ∈ s, m i • e i)) := by
  classical
  change MatchesEuler _ _
  induction s using Finset.induction_on with
  | empty => simpa using matches_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact matches_mul (matches_zpow (h i (by simp)) _)
      (ih (fun j hj ↦ h j (by simp [hj])))

/-- The actual complex Taylor series of the normalized eta quotient has the
integral Euler coordinates given by its divisor sums. -/
theorem taylor_etaUnitAtZero_eq_eulerProduct (N : ℕ) (r : ℕ → ℤ) :
    taylorAtZero (etaUnitAtZero N r) =
      PowerSeries.map (Int.castRingHom ℂ) (EulerRoot.product (fun i ↦ etaExponent N r (i+1))) := by
  let f (d : ℕ) (z : ℂ) := eulerUnit (z^d)
  have base (d : ℕ) (hd : 0 < d) : MatchesEuler (f d) (dilationPattern d) := by
    have hE : AnalyticAt ℂ eulerUnit 0 :=
      ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
    have hEd : AnalyticAt ℂ eulerUnit ((0 : ℂ)^d) := by simpa [zero_pow hd.ne'] using hE
    exact ⟨hEd.comp (f := fun q : ℂ ↦ q^d) (by fun_prop), by simp [f, zero_pow hd.ne'],
      taylor_dilated d hd⟩
  have h := (signed_euler_product_germ N.divisors f dilationPattern r
    (fun d hd ↦ base d (Nat.pos_of_mem_divisors hd))).2.2
  have hfun : (∏ d ∈ N.divisors, (f d)^(r d)) = etaUnitAtZero N r := by
    funext z
    simp [etaUnitAtZero, f]
  have hexp : (∑ d ∈ N.divisors, r d • dilationPattern d) = fun i ↦ etaExponent N r (i+1) := by
    funext i
    simp [etaExponent, dilationPattern, Finset.sum_filter, mul_ite]
  rwa [hfun, hexp] at h

/-- Identifies the ordinary q-expansion with the base change of the explicit
integral Euler product after the leading q-power has been divided out. -/
theorem normalizedEtaProduct_qExpansion_eq_eulerProduct (N : ℕ) (r : ℕ → ℤ) (b : ℤ)
    (hb : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * b) :
    UpperHalfPlane.qExpansion 1 (normalizedEtaProduct N r b) =
      PowerSeries.map (Int.castRingHom ℂ) (EulerRoot.product (fun i ↦ etaExponent N r (i+1))) := by
  apply Eq.trans (qExpansion_normalizedEtaProduct_of_values N r b _)
    (taylor_etaUnitAtZero_eq_eulerProduct N r)
  intro z
  rw [normalizedEtaProduct, etaProduct_eq_leading_mul_unit N r b hb z]
  exact mul_div_cancel_left₀ _ (zpow_ne_zero b (Function.Periodic.qParam_ne_zero _))

/-- The integral binomial Euler factors commute with extension of coefficients,
including for negative integer exponents. -/
theorem EulerRoot.map_int_factor (R : Type*) [CommRing R] [BinomialRing R] (i : ℕ) (a : ℤ) :
    PowerSeries.map (Int.castRingHom R) (factor i a) = factor i (a : R) := by
  let φ := PowerSeries.map (Int.castRingHom R)
  obtain ⟨u, hu, hz⟩ := factor_int (R := ℤ) i a
  obtain ⟨v, hv, hr⟩ := factor_int (R := R) i a
  have huv : (Units.map φ.toMonoidHom) u = v := Units.ext (by
    simp [φ, hu, hv])
  change φ (factor i a) = _
  rw [show factor i a = ((u^a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) by simpa using hz, hr]
  exact congrArg Units.val ((map_zpow (Units.map φ.toMonoidHom) u a).trans
    (congrArg (fun w => w^a) huv))

/-- Any coefficient extension to a binomial ring preserves an integral Euler product. -/
theorem EulerRoot.map_int_product (R : Type*) [CommRing R] [BinomialRing R] (e : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom R) (product e) = product (fun i ↦ (e i : R)) := by
  ext n
  rw [coeff_map, ← coeff_prefix_stable e (le_refl n), ← coeff_prefix_stable _ (le_refl n),
    ← coeff_map]
  simp [partialProduct, map_int_factor]

/-- If an integral model has the normalized analytic eta q-expansion, then its
ℓ-adic Euler coordinates, prior to reduction, are the same integers. -/
theorem padic_exponents_of_eta_qExpansion {N : ℕ} {r : ℕ → ℤ} {b : ℤ}
    (p : ℕ) [Fact p.Prime] (model : PowerSeries ℤ)
    (series : UpperHalfPlane.qExpansion 1 (normalizedEtaProduct N r b) =
      PowerSeries.map (Int.castRingHom ℂ) model)
    (value : ∀ z : UpperHalfPlane, normalizedEtaProduct N r b z =
      etaUnitAtZero N r (Periodic.qParam 1 z)) :
    EulerRoot.exponents (PowerSeries.map (Int.castRingHom ℤ_[p]) model) =
      fun i ↦ (etaExponent N r (i+1) : ℤ_[p]) := by
  have eqm : model = EulerRoot.product fun i ↦ etaExponent N r (i+1) :=
    PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
      (series.symm.trans ((qExpansion_normalizedEtaProduct_of_values N r b value).trans
        (taylor_etaUnitAtZero_eq_eulerProduct N r)))
  rw [eqm, EulerRoot.map_int_product, EulerRoot.exponents_product]

/-- Reduction of the actual normalized q-expansion gives the eta pattern at every
positive Fourier index. -/
theorem padic_pattern_of_eta_qExpansion {N : ℕ} {r : ℕ → ℤ} {b : ℤ}
    (p : ℕ) [Fact p.Prime] (model : PowerSeries ℤ)
    (series : UpperHalfPlane.qExpansion 1 (normalizedEtaProduct N r b) =
      PowerSeries.map (Int.castRingHom ℂ) model)
    (value : ∀ z : UpperHalfPlane, normalizedEtaProduct N r b z =
      etaUnitAtZero N r (Periodic.qParam 1 z)) (n : ℕ) (hn : 0 < n) :
    EulerRoot.pattern p (PowerSeries.map (Int.castRingHom ℤ_[p]) model) n =
      (etaExponent N r n : ZMod p) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [EulerRoot.pattern, padic_exponents_of_eta_qExpansion p model series value]

end OggCES.J0
