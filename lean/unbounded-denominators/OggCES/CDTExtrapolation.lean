module

public import OggCES.CDTSplitVariables
public import OggCES.CDTLeadingTerm
public import OggCES.EtaCoefficients
public import Mathlib.Analysis.Complex.Liouville

/-! Cauchy and arithmetic estimates for the extrapolation in CDT §2.2. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Finset Metric J0

theorem cauchy_taylor_bound {f : ℂ → ℂ} {r C : ℝ} (hr : 0 < r)
    (hol : DiffContOnCl ℂ f (ball 0 r))
    (bound : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(taylorAtZero f).coeff n‖ ≤ C / r^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hol bound
  simp only [taylorAtZero, PowerSeries.coeff_mk, norm_mul, norm_div, norm_one,
    Complex.norm_natCast]
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  simpa only [mul_div_assoc] using h

/-- A finite sum of separated holomorphic columns on a polydisc.
The Cauchy loss is indexed by total degree, rather than by a box cutoff. -/
theorem split_cauchy_bound {I : Type*} [Fintype I] {d : ℕ}
    (c : (Fin d → I) → ℤ) (G : I → ℂ → ℂ) {r B : ℝ} (hr : 0 < r)
    (hol : ∀ i, DiffContOnCl ℂ (G i) (ball 0 r))
    (bound : ∀ i z, z ∈ sphere 0 r → ‖G i z‖ ≤ B) (v : Fin d →₀ ℕ) :
    ‖MvPowerSeries.coeff v (∑ i, (c i : ℂ) • splitSeries (fun j ↦ taylorAtZero (G j)) i)‖ ≤
      (Fintype.card I ^ d : ℕ) * ‖c‖ * B^d / r^v.degree := by
  classical
  let term (i : Fin d → I) := (c i : ℂ) * ∏ s, (taylorAtZero (G (i s))).coeff (v s)
  have rewriteSum : MvPowerSeries.coeff v (∑ i, (c i : ℂ) • splitSeries (fun j ↦ taylorAtZero (G j)) i) =
      ∑ i, term i := by simp only [map_sum, map_smul]; rfl
  have col (i : Fin d → I) : ‖term i‖ ≤ ‖c‖ * (B^d / r^v.degree) := by
    change ‖(c i : ℂ) * _‖ ≤ _
    rw [norm_mul, norm_prod]
    apply mul_le_mul _ _ (by positivity) (norm_nonneg c)
    · simpa [Int.norm_eq_abs] using norm_le_pi_norm c i
    · calc
        _ ≤ ∏ s, B / r^(v s) := by
          apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          exact fun s _ ↦ cauchy_taylor_bound hr (hol _) (bound _) (v s)
        _ = _ := by simp [prod_div_distrib, Finsupp.degree_eq_sum, prod_pow_eq_pow_sum]
  rw [rewriteSum]
  calc
    _ ≤ ∑ i, ‖term i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d → I, ‖c‖ * (B^d / r^v.degree) := sum_le_sum (fun i _ ↦ col i)
    _ = _ := by simp [nsmul_eq_mul, mul_div_assoc, mul_assoc]

/-- A nonzero lowest integer coefficient and an expanding parameter change
give the lower bound used against Cauchy's upper bound. -/
theorem expansion_lower_bound {σ : Type*} [Fintype σ] {F : MvPowerSeries σ ℚ} (v : σ →₀ ℕ)
    (low : ∀ k : σ →₀ ℕ, k.degree < v.degree → MvPowerSeries.coeff k F = 0)
    (nonzero : MvPowerSeries.coeff v F ≠ 0)
    (t : σ → MvPowerSeries σ ℚ) (ht : ∀ s, (t s).constantCoeff = 1)
    (integer : ∃ S : MvPowerSeries σ ℤ, S.map (Int.castRingHom ℚ) =
      MvPowerSeries.subst (fun s ↦ MvPowerSeries.X s * t s) F)
    (u : σ → MvPowerSeries σ ℂ) {b : ℂ} (lin : ∀ s, (u s).constantCoeff = b)
    (H : MvPowerSeries σ ℂ) (hH : H.constantCoeff = 1) :
    ‖b‖^v.degree ≤ ‖MvPowerSeries.coeff v
      (MvPowerSeries.subst (fun s ↦ MvPowerSeries.X s * u s) (F.map (Rat.castHom ℂ)) * H)‖ := by
  obtain ⟨a, ha⟩ := leading_integer v low t ht integer
  have na : a ≠ 0 := by rintro rfl; simp_all
  have h1 : (1:ℝ) ≤ ‖(a:ℂ)‖ := by
    simpa [Int.norm_eq_abs] using (show (1:ℝ) ≤ |(a:ℝ)| by exact_mod_cast Int.one_le_abs na)
  rw [coeff_pullback_at_lowest v _ u H hH lin, MvPowerSeries.coeff_map, ← ha,
    Rat.coe_castHom, Rat.cast_intCast, norm_mul, norm_pow]
  · exact le_mul_of_one_le_left (by positivity) h1
  · intro k hk
    rw [MvPowerSeries.coeff_map, low k hk, map_zero]

end OggCES.CDT
