module

public import OggCES.CDTExtrapolation

/-! Analytic coefficient heights for the integer jet system in CDT §2.1. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Finset Metric J0
attribute [local instance] Matrix.seminormedAddCommGroup

/-- The coefficient height of the jet matrix is controlled by the radius
of convergence and the dimension of the polydisc. -/
theorem split_jet_height {I : Type*} [Fintype I] (f : I → PowerSeries ℤ) (G : I → ℂ → ℂ)
    (taylor : ∀ i, (f i).map (Int.castRingHom ℂ) = taylorAtZero (G i))
    {r B : ℝ} (hr : 0 < r) (r1 : r ≤ 1) (hB : 0 ≤ B)
    (hol : ∀ i, DiffContOnCl ℂ (G i) (ball 0 r))
    (bound : ∀ i z, z ∈ sphere 0 r → ‖G i z‖ ≤ B) (d n : ℕ) :
    ‖jetMatrix n (@splitSeries I ℤ _ d f)‖ ≤ B^d / r^n := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro v i
  change ‖∏ s, (f (i s)).coeff (v.val s)‖ ≤ _
  rw [norm_prod]
  calc
    _ ≤ ∏ s, B / r^(v.val s) := by
      apply prod_le_prod₀ fun _ _ ↦ norm_nonneg _
      intro s _
      have h := cauchy_taylor_bound hr (hol (i s)) (bound (i s)) (v.val s)
      rw [← taylor, PowerSeries.coeff_map] at h
      simpa [Int.norm_eq_abs] using h
    _ = B^d / r^v.val.degree := by simp [prod_div_distrib, Finsupp.degree_eq_sum, prod_pow_eq_pow_sum]
    _ ≤ B^d / r^n := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_of_le_one hr.le r1 (mem_jets.mp v.property)

/-- Explicit analytic height bound for nonzero integral auxiliary functions,
with the exact number of low-degree coefficients as the numerator of the
Dirichlet exponent. -/
theorem holomorphic_auxiliary {I : Type*} [Fintype I] (f : I → PowerSeries ℤ)
    (indep : LinearIndependent ℤ (fun i n ↦ (f i).coeff n)) (G : I → ℂ → ℂ)
    (taylor : ∀ i, (f i).map (Int.castRingHom ℂ) = taylorAtZero (G i))
    {r B : ℝ} (hr : 0 < r) (r1 : r ≤ 1) (hB : 0 ≤ B)
    (hol : ∀ i, DiffContOnCl ℂ (G i) (ball 0 r))
    (bound : ∀ i z, z ∈ sphere 0 r → ‖G i z‖ ≤ B) (d n : ℕ)
    (more : (d+n).choose n < Fintype.card I ^ d) :
    ∃ c : (Fin d → I) → ℤ, (∑ i, c i • splitSeries f i) ≠ 0 ∧
      ((n+1 : ℕ) : ℕ∞) ≤ (∑ i, c i • splitSeries f i).order ∧
      ‖c‖ ≤ (((Fintype.card I ^ d : ℕ) : ℝ) * max 1 (B^d/r^n)) ^
        (((d+n).choose n : ℝ) / ((Fintype.card I ^ d : ℕ) - ((d+n).choose n : ℝ))) := by
  obtain ⟨c, nc, vanish, ht⟩ := split_auxiliary f indep d n more
  refine ⟨c, nc, vanish, ht.trans ?_⟩
  have h := split_jet_height f G taylor hr r1 hB hol bound d n
  have diff : (0:ℝ) < ((Fintype.card I ^ d : ℕ) : ℝ) - ((d+n).choose n : ℝ) :=
    sub_pos.mpr (by exact_mod_cast more)
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
    (max_le_max_left 1 h) (by positivity)) (div_nonneg (by positivity) diff.le)

end OggCES.CDT
