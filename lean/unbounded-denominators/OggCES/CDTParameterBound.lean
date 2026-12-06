module

public import OggCES.CDTAuxiliaryInequality
public import OggCES.AlgebraicRootExpansion

/-! A one-variable arithmetic holonomy bound in an integral coordinate.
We adjoin powers of the parameter to a family independent over ℚ(p). -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Metric J0 Filter

/-- Inner and outer analytic realizations of an integral formal series. -/
structure TwoDiscs (f : PowerSeries ℤ) (u : PowerSeries ℂ) (r B T : ℝ) where
  inner : ℂ → ℂ
  outer : ℂ → ℂ
  inner_series : f.map (Int.castRingHom ℂ) = taylorAtZero inner
  outer_series : PowerSeries.subst (PowerSeries.X * u) (taylorAtZero inner) = taylorAtZero outer
  inner_regular : DiffContOnCl ℂ inner (ball 0 r)
  outer_regular : DiffContOnCl ℂ outer (ball 0 1)
  inner_norm : ∀ z ∈ sphere 0 r, ‖inner z‖ ≤ B
  outer_norm : ∀ z ∈ sphere 0 1, ‖outer z‖ ≤ T

private theorem analytic_center {g : ℂ → ℂ} {r : ℝ} (pos : 0 < r)
    (reg : DiffContOnCl ℂ g (ball 0 r)) : AnalyticAt ℂ g 0 :=
  reg.differentiableOn.analyticAt (ball_mem_nhds _ pos)

def powerColumn {p f : PowerSeries ℤ} {u : PowerSeries ℂ} {r B T L : ℝ}
    (a : TwoDiscs p u r 1 L) (v : TwoDiscs f u r B T) (hr : 0 < r)
    (hL : 1 ≤ L) (hT : 0 ≤ T) {D : ℕ} (k : Fin D) :
    TwoDiscs (p^k.val * f) u r B (L^D * T) where
  inner := a.inner^k.val * v.inner
  outer := a.outer^k.val * v.outer
  inner_regular := ⟨(a.inner_regular.differentiableOn.pow k.val).mul v.inner_regular.differentiableOn,
    (a.inner_regular.continuousOn.pow k.val).mul v.inner_regular.continuousOn⟩
  outer_regular := ⟨(a.outer_regular.differentiableOn.pow k.val).mul v.outer_regular.differentiableOn,
    (a.outer_regular.continuousOn.pow k.val).mul v.outer_regular.continuousOn⟩
  inner_series := by
    rw [map_mul, map_pow, a.inner_series, v.inner_series,
      taylorAtZero_mul ((analytic_center hr a.inner_regular).pow _) (analytic_center hr v.inner_regular),
      RootExpansion.taylorAtZero_pow (analytic_center hr a.inner_regular)]
  outer_series := by
    have hs : PowerSeries.HasSubst (PowerSeries.X * u) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [taylorAtZero_mul ((analytic_center hr a.inner_regular).pow _) (analytic_center hr v.inner_regular),
      RootExpansion.taylorAtZero_pow (analytic_center hr a.inner_regular), PowerSeries.subst_mul hs,
      PowerSeries.subst_pow hs, a.outer_series, v.outer_series,
      taylorAtZero_mul ((analytic_center one_pos a.outer_regular).pow _) (analytic_center one_pos v.outer_regular),
      RootExpansion.taylorAtZero_pow (analytic_center one_pos a.outer_regular)]
  inner_norm z hz := by
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
    calc
      _ ≤ 1^k.val * ‖v.inner z‖ := by gcongr; exact a.inner_norm _ hz
      _ ≤ B := by simpa using v.inner_norm _ hz
  outer_norm z hz := by
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
    calc
      _ ≤ L^k.val * T := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (a.outer_norm _ hz) _)
        (v.outer_norm _ hz) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hL) _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL k.isLt.le) hT

/-- A finite estimate for every truncation, in terms of the number of
functions independent over ℚ(p) and the two boundary norms of p. -/
theorem parameter_bound {I K : Type*} [Fintype I] [Field K] [Algebra (RatFunc ℚ) K]
    (embed : PowerSeries ℤ →+* K) (p : PowerSeries ℤ)
    (parameter : embed p = algebraMap (RatFunc ℚ) K RatFunc.X) (f : I → PowerSeries ℤ)
    (indep : LinearIndependent (RatFunc ℚ) (fun i ↦ embed (f i))) {u : PowerSeries ℂ}
    {r B T L : ℝ} (a : TwoDiscs p u r 1 L) (v : ∀ i, TwoDiscs (f i) u r B T)
    (hr : 0 < r) (r1 : r ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T) (hL : 1 ≤ L)
    (expand : 1 ≤ ‖u.constantCoeff‖) (D n : ℕ) (more : n+1 < Fintype.card I * D) :
    ‖u.constantCoeff‖^(n+1) ≤ ((Fintype.card I * D : ℕ) : ℝ) *
      ((((Fintype.card I * D : ℕ) : ℝ) * max 1 (B/r^n)) ^
        (((n+1 : ℕ) : ℝ) / ((Fintype.card I * D : ℕ) - ((n+1 : ℕ) : ℝ)))) * (L^D * T) := by
  let V (j : I × Fin D) := powerColumn a (v j.1) hr hL hT j.2
  have rows : (1+n).choose n = n+1 := by rw [Nat.add_comm, Nat.choose_succ_self_right]
  have e := auxiliary_inequality _ (independent_parameter_columns embed p parameter f indep D)
    (fun j ↦ (V j).inner) (fun j ↦ (V j).outer) u 1 (by simp) (fun j ↦ (V j).inner_series)
    (fun j ↦ by simpa using (V j).outer_series) hr r1 hB (by positivity : 0 ≤ L^D * T) expand
    (fun j ↦ (V j).inner_regular) (fun j ↦ (V j).inner_norm)
    (fun j ↦ (V j).outer_regular) (fun j ↦ (V j).outer_norm) 1 n (by simpa [rows] using more)
  simpa [rows] using e

end OggCES.CDT

