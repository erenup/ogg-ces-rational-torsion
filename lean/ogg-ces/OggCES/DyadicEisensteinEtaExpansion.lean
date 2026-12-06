import OggCES.DyadicEtaTransformation
import OggCES.ActualIntegralUnitComparison

/-! # Rational lifts of weight-zero products of E₆ and eta factors -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup UpperHalfPlane ModularForm EisensteinSeries PowerSeries IntegralFourier FourierDivisor
open scoped MatrixGroups Manifold

/-- A holomorphic product E₆∏η(dz)ʳᵈ with integral leading order and weight-zero
Γ₀(N) transformation lifts to ℚ(X₀(N)) when meromorphic at the cusps.
The Fourier lift allows the interior zeros of E₆. -/
theorem rational_e6_eta_product {N : ℕ} (np : 0 < N) (r : ℕ → ℤ) (b : ℤ)
    (ord : ∑ d ∈ N.divisors, (d:ℤ)*r d = 24*b)
    (inv : ∀ g ∈ Gamma0 N, ∀ z : ℍ, E₆ (g • z)*etaProduct N r (g • z) = E₆ z*etaProduct N r z)
    (cusps : ∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm N ((E₆ : ℍ→ℂ)*etaProduct N r) g) 0) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f ((E₆ : ℍ→ℂ)*etaProduct N r) := by
  let H := (E₆ : ℍ→ℂ)*etaProduct N r
  obtain ⟨u,u1,su⟩ := normalizedEtaProduct_qExpansion_integral N r b ord
  have a := analyticAt_normalizedEtaProduct N r b ord
  have a6 := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have c6 : constantCoeff e6 = 1 := by simp [e6,← coeff_zero_eq_constantCoeff_apply]
  let e := (PowerSeries.isUnit_iff_constantCoeff.mpr (c6 ▸ isUnit_one)).unit
  have ce : e.val = e6 := IsUnit.unit_spec _
  have whole : constantCoeff (e*u).val = 1 := by rw [Units.val_mul,map_mul,ce,c6,u1,one_mul]
  have normH : (fun z : ℍ ↦ H z / (Function.Periodic.qParam 1 z)^b) =
      (E₆ : ℍ→ℂ)*normalizedEtaProduct N r b := by
    funext z
    exact mul_div_assoc _ _ _
  have analytic : AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z / (Function.Periodic.qParam 1 z)^b)) 0 := by
    rw [normH,UpperHalfPlane.cuspFunction_mul a6.continuousAt a.continuousAt]
    exact a6.mul a
  have coeff : qExpansion 1 (fun z : ℍ ↦ H z / (Function.Periodic.qParam 1 z)^b) =
      PowerSeries.map (Int.castRingHom ℂ) (e*u).val := by
    rw [normH,UpperHalfPlane.qExpansion_mul a6 a,qExpansion_e6,su,Units.val_mul,map_mul,ce]
  obtain ⟨f,rep,_⟩ := RationalUnit.lift np b (e*u) ((ModularFormClass.holo E₆).mul (etaProduct_holomorphic N r))
    inv cusps whole analytic coeff
  exact ⟨f,rep⟩

/-- Exponents for 1/(η(z)η(tz))⁶, including multiplicities at coincident indices. -/
def correctionWeights (t d : ℕ) : ℤ := (if d=1 then -6 else 0) + (if d=t then -6 else 0)

theorem correction_leading_sum {t : ℕ} (tp : 0 < t) :
    ∑ d ∈ t.divisors, (d:ℤ)*correctionWeights t d = -6-6*(t:ℤ) := by
  have one : 1 ∈ t.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,tp.ne'⟩
  have top : t ∈ t.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,tp.ne'⟩
  simp [correctionWeights,mul_add,mul_ite,Finset.sum_add_distrib,one,top]
  ring

theorem correction_eta_product {t : ℕ} (tp : 0 < t) (z : ℍ) :
    etaProduct t (correctionWeights t) z = (eta z)^(-6:ℤ) * (eta ((t:ℂ)*z))^(-6:ℤ) := by
  let a (d : ℕ) := eta ((d:ℂ)*z)
  have nz (d : ℕ) (hd : d ∈ t.divisors) : a d ≠ 0 := eta_ne_zero
    (by simpa [Complex.mul_im] using mul_pos (show (0:ℝ)<d by exact_mod_cast Nat.pos_of_mem_divisors hd) z.im_pos)
  have one : 1 ∈ t.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,tp.ne'⟩
  have top : t ∈ t.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,tp.ne'⟩
  have term (d k : ℕ) : (a d)^(if d=k then -6 else 0:ℤ) = if d=k then (a k)^(-6:ℤ) else 1 := by
    by_cases eqn : d=k
    · subst d; simp
    · simp [eqn]
  change (∏ d ∈ t.divisors, a d^correctionWeights t d) = _
  calc
    _ = ∏ d ∈ t.divisors, ((if d=1 then (a 1)^(-6:ℤ) else 1)*(if d=t then (a t)^(-6:ℤ) else 1)) := by
      apply Finset.prod_congr rfl
      intro d hd
      rw [correctionWeights,zpow_add₀ (nz d hd),term,term]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [one,top,a]

/-- The analytic correction is the integral Laurent product E₆/(η(z)η(tz))⁶. -/
theorem e6_correction_identity {t : ℕ} (tp : 0 < t) (z : ℍ) :
    E₆ z * etaProduct t (correctionWeights t) z =
      gammaThree z * (eta z/eta ((t:ℂ)*z))^6 := by
  have nz : eta ((t:ℂ)*z) ≠ 0 := eta_ne_zero (dilatePoint t tp z).im_pos
  rw [correction_eta_product tp,gammaThree]
  field_simp [eta_ne_zero z.im_pos,nz]

end OggCES.J0.DyadicCharacter
