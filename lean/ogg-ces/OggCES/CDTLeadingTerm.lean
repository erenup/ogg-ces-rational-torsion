import OggCES.CDTAuxiliarySeries
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Initial coefficients under the change of coordinates in CDT §2.2. -/

section
noncomputable section
namespace OggCES.CDT

open MvPowerSeries Finsupp
variable {σ R : Type*} [Fintype σ] [CommRing R]

omit [Fintype σ] in
private theorem degree_strictMono : StrictMono (Finsupp.degree (σ := σ) (R := ℕ)) := by
  intro a b h
  obtain ⟨c, hc⟩ := le_iff_exists_add.mp h.le
  have nonzero : c ≠ 0 := by
    intro eq
    exact h.ne (by simpa only [eq, add_zero] using hc.symm)
  have positive : 0 < c.degree :=
    Nat.pos_of_ne_zero (fun eq ↦ nonzero ((Finsupp.degree_eq_zero_iff c).mp eq))
  rw [hc, map_add]
  exact Nat.lt_add_of_pos_right positive

theorem diagonal_hasSubst (u : σ → MvPowerSeries σ R) :
    HasSubst (fun s ↦ X s * u s) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ by simp

theorem coeff_diagonal_subst {F : MvPowerSeries σ R} (v : σ →₀ ℕ)
    (low : ∀ k : σ →₀ ℕ, k.degree < v.degree → coeff k F = 0)
    (u : σ → MvPowerSeries σ R) :
    coeff v (subst (fun s ↦ X s * u s) F) =
      coeff v F * v.prod (fun s n ↦ (constantCoeff (u s))^n) := by
  classical
  have fact (k : σ →₀ ℕ) :
      (k.prod fun s n ↦ (X s * u s)^n) = monomial k 1 * k.prod (fun s n ↦ (u s)^n) := by
    simp only [mul_pow, Finsupp.prod_mul, monomial_one_eq]
  rw [coeff_subst (diagonal_hasSubst u), finsum_eq_single _ v, fact, coeff_monomial_mul]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro k ne
    rw [fact, coeff_monomial_mul]
    by_cases h : k ≤ v
    · rw [low k (degree_strictMono (lt_of_le_of_ne h ne)), zero_smul]
    · simp [h]

omit [Fintype σ] in
theorem coeff_mul_at_lowest {F : MvPowerSeries σ R} (v : σ →₀ ℕ)
    (low : ∀ k : σ →₀ ℕ, k.degree < v.degree → coeff k F = 0) (H : MvPowerSeries σ R) :
    coeff v (F * H) = coeff v F * constantCoeff H := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (v, 0)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨a,b⟩ mem ne
    have eq : a+b = v := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
    have lt : a < v := lt_of_le_of_ne (eq ▸ le_self_add) (by
      rintro rfl
      have hb : b = 0 := add_left_cancel (eq.trans (add_zero a).symm)
      exact ne (by rw [hb]))
    simp only [low a (degree_strictMono lt), zero_mul]
  · simp

theorem coeff_pullback_at_lowest {F : MvPowerSeries σ R} (v : σ →₀ ℕ)
    (low : ∀ k : σ →₀ ℕ, k.degree < v.degree → coeff k F = 0)
    (u : σ → MvPowerSeries σ R) (H : MvPowerSeries σ R) (hH : constantCoeff H = 1)
    {b : R} (lin : ∀ s, constantCoeff (u s) = b) :
    coeff v (subst (fun s ↦ X s * u s) F * H) = coeff v F * b^v.degree := by
  rw [coeff_mul_at_lowest, hH, mul_one, coeff_diagonal_subst v low]
  · simp only [lin, Finsupp.prod, degree_apply, Finset.prod_pow_eq_pow_sum]
  · intro k hk
    rw [coeff_diagonal_subst k (fun t ht ↦ low t (ht.trans hk)), low k hk, zero_mul]

/-- The lowest-degree coefficient is integral before reparametrization
whenever it is integral after a change of parameters tangent to the identity. -/
theorem leading_integer {F : MvPowerSeries σ ℚ} (v : σ →₀ ℕ)
    (low : ∀ k : σ →₀ ℕ, k.degree < v.degree → coeff k F = 0)
    (u : σ → MvPowerSeries σ ℚ) (linear : ∀ s, constantCoeff (u s) = 1)
    (integer : ∃ S : MvPowerSeries σ ℤ, S.map (Int.castRingHom ℚ) = subst (fun s ↦ X s * u s) F) :
    ∃ a : ℤ, (a : ℚ) = coeff v F := by
  obtain ⟨S,eq⟩ := integer
  refine ⟨coeff v S, ?_⟩
  have h := congrArg (coeff v) eq
  simpa [coeff_diagonal_subst v low, linear] using h

end OggCES.CDT
