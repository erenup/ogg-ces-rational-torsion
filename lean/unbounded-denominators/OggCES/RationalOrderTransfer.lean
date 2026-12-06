module

public import OggCES.DiscValuation
public import OggCES.AlgebraicDiscSupport

/-! Pulling divisor divisibility back to a disk does not require a choice of
embedding of every geometric point. A bounded valuation on the rational
normalization is trivial, or is a positive multiple of one closed-point order. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.DiscCenter

open WithZero IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Polynomial RatFunc Topology

/-- If two discrete valuations have the same valuation ring, divisibility of
the normalized order transfers even when the first order is ramified. -/
theorem dvd_order_of_equiv {K : Type*} [Field K] (w v : Valuation K ℤᵐ⁰)
    (eqv : w.IsEquiv v) (π : K) (hπ : v π = exp (-1 : ℤ))
    (x : K) (n : ℕ) (hx : (n : ℤ) ∣ -log (v x)) : (n : ℤ) ∣ -log (w x) := by
  by_cases hz : x = 0
  · simp [hz]
  let i := -log (v x)
  have ne : v x ≠ 0 := (map_ne_zero v).mpr hz
  have ep : v (π^i) = v x := by simp [hπ,i,exp_log ne]
  have e : w (π^i) = w x := le_antisymm ((eqv _ _).mpr ep.le) ((eqv _ _).mpr ep.ge)
  have pn : π ≠ 0 := fun h ↦ exp_ne_zero (a := (-1:ℤ)) (hπ.symm.trans (h ▸ map_zero _))
  have nz : w π ≠ 0 := (map_ne_zero w).mpr pn
  rw [← e,map_zpow₀,← exp_log nz,← exp_zsmul,log_exp]
  obtain ⟨k,hk⟩ := hx
  refine ⟨-(k * log (w π)),?_⟩
  rw [show i = (n : ℤ) * k from hk]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring

/-- Divisibility of a rational affine divisor is preserved by every discrete
valuation bounded on its Dedekind coordinate ring. -/
theorem dvd_order_of_affine_divisor {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (w : Valuation K ℤᵐ⁰)
    (bounded : ∀ r : R, w (algebraMap R K r) ≤ 1) (x : K) (n : ℕ)
    (divisor : ∀ p : HeightOneSpectrum R, (n : ℤ) ∣ -log (p.valuation K x)) :
    (n : ℤ) ∣ -log (w x) := by
  classical
  by_cases ht : ∃ t : R, t ≠ 0 ∧ w (algebraMap R K t) < 1
  · obtain ⟨t,nt,small⟩ := ht
    let j := (algebraMap R K).codRestrict w.valuationSubring.toSubring bounded
    let I := (IsLocalRing.maximalIdeal w.valuationSubring).comap j
    have mem (u : R) : u ∈ I ↔ w (algebraMap R K u) < 1 := w.mem_maximalIdeal_iff
    have ni : I ≠ ⊥ := fun e ↦ nt (Ideal.mem_bot.mp (e ▸ (mem t).mpr small))
    let p : HeightOneSpectrum R := ⟨I,Ideal.comap_isPrime j _,ni⟩
    have nwt : w (algebraMap R K t) ≠ 0 :=
      (map_ne_zero w).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr nt)
    have proper : w.valuationSubring ≠ ⊤ := by
      intro h
      have inv : (algebraMap R K t)⁻¹ ∈ w.valuationSubring := h ▸ trivial
      change w (algebraMap R K t)⁻¹ ≤ 1 at inv
      rw [map_inv₀] at inv
      exact (one_lt_inv_iff₀.mpr ⟨lt_of_le_of_ne zero_le nwt.symm,small⟩).not_ge inv
    have inc : valuationSubringAtPrime K p ≤ w.valuationSubring := by
      intro y hy
      rw [valuationSubringAtPrime_eq_valuationSubring] at hy
      obtain ⟨a,d,hd⟩ := exists_primeCompl_mul_eq_of_integer p y hy
      have wd : w (algebraMap R K d.val) = 1 :=
        le_antisymm (bounded _) (le_of_not_gt (fun h ↦ d.property ((mem _).mpr h)))
      have eqn := congrArg w hd
      rw [map_mul,wd,mul_one] at eqn
      change w y ≤ 1
      exact eqn ▸ bounded a
    have same : w.IsEquiv (p.valuation K) := (Valuation.isEquiv_iff_valuationSubring _ _).mpr
      ((ValuationSubring.eq_of_le_of_ne_top _ inc proper).symm.trans
        (valuationSubringAtPrime_eq_valuationSubring (K := K) p))
    obtain ⟨π,hπ⟩ := p.valuation_exists_uniformizer K
    exact dvd_order_of_equiv w _ same π hπ x n (divisor p)
  · have unit (r : R) (nr : r ≠ 0) : w (algebraMap R K r) = 1 :=
      le_antisymm (bounded _) (le_of_not_gt fun h ↦ ht ⟨r,nr,h⟩)
    obtain ⟨a,b,nb,rfl⟩ := IsFractionRing.div_surjective R x
    by_cases na : a = 0
    · simp [na]
    · rw [map_div₀,unit _ na,unit _ (mem_nonZeroDivisors_iff_ne_zero.mp nb)]
      simp

/-! Boundedness over the rational affine coordinate ring. -/
theorem normalization_bounded_of_analytic_coordinate {L : Type*} [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] (K : Type*) [Field K] [Algebra ℚ[X] K]
    [Algebra ℚ⟮X⟯ K] [IsScalarTower ℚ[X] ℚ⟮X⟯ K] [FunctionField ℚ K] [Algebra.IsSeparable ℚ⟮X⟯ K]
    {β : L} (J : L → L) (hol : AnalyticAt L J β) (ρ : K →+* germs β)
    (coordinate : (ρ (algebraMap ℚ⟮X⟯ K RatFunc.X)).val = (J : Filter.Germ (𝓝[≠] β) L)) :
    ∀ r : FunctionField.ringOfIntegers ℚ K,
      ((germValuation β).comap ρ) (algebraMap (FunctionField.ringOfIntegers ℚ K) K r) ≤ 1 := by
  let w := (germValuation β).comap ρ
  intro r
  apply bounded_integral_closure (A := ℚ[X]) w _ ((IsIntegralClosure.isIntegral_iff
    (A := FunctionField.ringOfIntegers ℚ K)).mpr ⟨r,rfl⟩)
  intro P
  change expNegOrder (germOrder β (ρ (algebraMap ℚ[X] K P)).val) ≤ 1
  rw [IsScalarTower.algebraMap_apply ℚ[X] ℚ⟮X⟯ K]
  let φ := ρ.comp (algebraMap ℚ⟮X⟯ K)
  change expNegOrder (germOrder β (φ (algebraMap ℚ[X] ℚ⟮X⟯ P)).val) ≤ 1
  rw [polynomial_germ_of_coordinate φ J coordinate]
  let Q := P.map (algebraMap ℚ L)
  have a := ((AnalyticOnNhd.eval_polynomial (𝕜 := L) Q) _ (Set.mem_univ _)).comp
    hol
  change expNegOrder (meromorphicOrderAt (fun q ↦ Polynomial.aeval (J q) P) β) ≤ 1
  have funEq : (fun q : L ↦ Polynomial.aeval (J q) P) = (fun q ↦ Q.eval q) ∘ J := by
    funext q
    simp [Q,Polynomial.eval_map,Polynomial.aeval_def]
  rw [funEq]
  exact (expNegOrder_anti a.meromorphicOrderAt_nonneg).trans_eq rfl


theorem rational_normalization_bounded {L : Type*} [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] [CharZero L] (K : Type*) [Field K] [Algebra ℚ[X] K]
    [Algebra ℚ⟮X⟯ K] [IsScalarTower ℚ[X] ℚ⟮X⟯ K] [FunctionField ℚ K] [Algebra.IsSeparable ℚ⟮X⟯ K]
    {β : L} (nz : β ≠ 0) (disc : ‖β‖ < 1) (ρ : K →+* germs β)
    (coordinate : (ρ (algebraMap ℚ⟮X⟯ K RatFunc.X)).val = ((TateJ.j : L → L) : Filter.Germ (𝓝[≠] β) L)) :
    ∀ r : FunctionField.ringOfIntegers ℚ K,
      ((germValuation β).comap ρ) (algebraMap (FunctionField.ringOfIntegers ℚ K) K r) ≤ 1 :=
  normalization_bounded_of_analytic_coordinate K TateJ.j
    ((TateJ.analyticAt_value JFourier.unitSeries disc).div analyticAt_id nz) ρ coordinate

/-- Application at a nonzero Tate parameter. The single global input about x
is its divisor on the rational affine normalization of the j-line. -/
theorem rational_divisor_dvd_tate_order {L : Type*} [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] [CharZero L] (K : Type*) [Field K] [Algebra ℚ[X] K]
    [Algebra ℚ⟮X⟯ K] [IsScalarTower ℚ[X] ℚ⟮X⟯ K] [FunctionField ℚ K] [Algebra.IsSeparable ℚ⟮X⟯ K]
    {β : L} (nz : β ≠ 0) (disc : ‖β‖ < 1) (ρ : K →+* germs β)
    (coordinate : (ρ (algebraMap ℚ⟮X⟯ K RatFunc.X)).val = ((TateJ.j : L → L) : Filter.Germ (𝓝[≠] β) L))
    (x : K) (n : ℕ) (divisor : ∀ p : HeightOneSpectrum (FunctionField.ringOfIntegers ℚ K),
      (n : ℤ) ∣ -log (p.valuation K x)) :
    (n : ℤ) ∣ -log (germValuation β (ρ x)) := by
  exact dvd_order_of_affine_divisor ((germValuation β).comap ρ)
    (rational_normalization_bounded K nz disc ρ coordinate) x n divisor

end OggCES.J0.DiscCenter
