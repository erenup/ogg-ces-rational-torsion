import OggCES.CDTPolynomialColumns
import OggCES.CDTSeparatedComposition

/-! Finite-order Cauchy–Siegel extrapolation in the integral parameter.
The auxiliary function and its leading monomial are chosen inside the proof. -/

section
noncomputable section
namespace OggCES.CDT

open Finset Metric MvPowerSeries J0

private theorem coordinate_constant {R : Type*} [CommRing R] {d : ℕ} (s : Fin d) (h : PowerSeries R) :
    constantCoeff (inCoordinate s h) = h.constantCoeff := by
  rw [inCoordinate_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst_single]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem map_columns {I : Type*} [Fintype I] {d : ℕ} (c : (Fin d → I) → ℤ)
    (f : I → PowerSeries ℤ) :
    (∑ i, c i • splitSeries f i).map (Int.castRingHom ℂ) =
      ∑ i, (c i : ℂ) • splitSeries (fun k ↦ (f k).map (Int.castRingHom ℂ)) i := by
  ext v
  have ent (i : Fin d → I) : coeff v (c i • splitSeries f i) = c i * ∏ s, (f (i s)).coeff (v s) := rfl
  have ent' (i : Fin d → I) : coeff v ((c i : ℂ) • splitSeries (fun k ↦ (f k).map (Int.castRingHom ℂ)) i) =
      (c i : ℂ) * ∏ s, (Int.castRingHom ℂ) ((f (i s)).coeff (v s)) := by
    change ((c i : ℂ) * ∏ s, PowerSeries.coeff _ (PowerSeries.map _ _)) = _
    simp only [PowerSeries.coeff_map]
  simp only [coeff_map, map_sum, ent, ent', map_mul, map_prod, Int.coe_castRingHom]

/-- A quantitative consequence with no auxiliary function, coefficient
vector, choice of vanishing order, or multivariate change of variables
among its hypotheses. Here X*u is the expanding parameter and h the multiplier. -/
theorem auxiliary_inequality {I : Type*} [Fintype I] (f : I → PowerSeries ℤ)
    (indep : LinearIndependent ℤ (fun i n ↦ (f i).coeff n)) (G K : I → ℂ → ℂ)
    (u h : PowerSeries ℂ) (h0 : h.constantCoeff = 1)
    (expG : ∀ i, (f i).map (Int.castRingHom ℂ) = taylorAtZero (G i))
    (expK : ∀ i, PowerSeries.subst (PowerSeries.X * u) (taylorAtZero (G i)) * h = taylorAtZero (K i))
    {r B T : ℝ} (hr : 0 < r) (r1 : r ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T) (expand : 1 ≤ ‖u.constantCoeff‖)
    (inside : ∀ i, DiffContOnCl ℂ (G i) (ball 0 r)) (small : ∀ i z, z ∈ sphere 0 r → ‖G i z‖ ≤ B)
    (outside : ∀ i, DiffContOnCl ℂ (K i) (ball 0 1)) (large : ∀ i z, z ∈ sphere 0 1 → ‖K i z‖ ≤ T)
    (d n : ℕ) (more : (d+n).choose n < Fintype.card I ^ d) :
    ‖u.constantCoeff‖^(n+1) ≤ ((Fintype.card I ^ d : ℕ) : ℝ) *
      ((((Fintype.card I ^ d : ℕ) : ℝ) * max 1 (B^d/r^n)) ^
        (((d+n).choose n : ℝ) / ((Fintype.card I ^ d : ℕ) - ((d+n).choose n : ℝ)))) * T^d := by
  obtain ⟨c, nc, vanish, ht⟩ := holomorphic_auxiliary f indep G expG hr r1 hB inside small d n more
  let F := ∑ i, c i • splitSeries f i
  let E := F.map (Int.castRingHom ℂ)
  obtain ⟨v, nv, ord⟩ := exists_coeff_ne_zero_and_order ((ne_zero_iff_order_finite (f := F)).mp nc)
  have deg : n+1 ≤ v.degree := by exact_mod_cast (show ((n+1:ℕ):ℕ∞) ≤ v.degree from ord ▸ vanish)
  have low (k : Fin d →₀ ℕ) (hk : k.degree < v.degree) : coeff k E = 0 := by
    change coeff k (F.map _) = _
    rw [coeff_map, coeff_of_lt_order, map_zero]
    rw [← ord]
    exact_mod_cast hk
  let U := fun s : Fin d ↦ inCoordinate s u
  let H := ∏ s : Fin d, inCoordinate s h
  have hc : constantCoeff H = 1 := by simp [H, map_prod, coordinate_constant, h0]
  have trans : subst (fun s ↦ X s * U s) E * H =
      ∑ i, (c i:ℂ) • splitSeries (fun j ↦ taylorAtZero (K j)) i := by
    change subst _ ((∑ i, c i • splitSeries f i).map _) * _ = _
    rw [map_columns, transform_columns]
    simp only [expG, expK]
  have nz : (1:ℝ) ≤ ‖coeff v E‖ := by
    change 1 ≤ ‖coeff v (F.map _)‖
    rw [coeff_map]
    simpa using (show (1:ℝ) ≤ |((coeff v F : ℤ):ℝ)| by exact_mod_cast Int.one_le_abs nv)
  have upper := split_cauchy_bound c K (r := 1) one_pos outside large v
  rw [← trans, coeff_pullback_at_lowest v low U H hc (fun s ↦ coordinate_constant s u),
    norm_mul, norm_pow, one_pow, div_one] at upper
  calc
    _ ≤ ‖u.constantCoeff‖^v.degree := pow_le_pow_right₀ expand deg
    _ ≤ ‖coeff v E‖ * ‖u.constantCoeff‖^v.degree := le_mul_of_one_le_left (by positivity) nz
    _ ≤ _ := upper
    _ ≤ _ := by gcongr

end OggCES.CDT
