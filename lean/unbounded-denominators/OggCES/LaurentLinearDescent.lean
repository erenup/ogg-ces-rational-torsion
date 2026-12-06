module

public import OggCES.LaurentEquationDescent

/-! Descent of a rational expression in one Laurent parameter to its
Fourier coefficient field. The denominator survives the projection. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.LaurentEquation

open Polynomial HahnSeries
open scoped Polynomial

theorem descend_fraction {K L : Type*} [Field K] [Field L] [Algebra K L]
    (t u : LaurentSeries K) (A B : L[X])
    (nz : B.eval₂ HahnSeries.C (change (algebraMap K L) t) ≠ 0)
    (frac : B.eval₂ HahnSeries.C (change (algebraMap K L) t) * change (algebraMap K L) u =
      A.eval₂ HahnSeries.C (change (algebraMap K L) t)) :
    ∃ a b : K[X], b.eval₂ HahnSeries.C t ≠ 0 ∧
      b.eval₂ HahnSeries.C t * u = a.eval₂ HahnSeries.C t := by
  let v := B.eval₂ HahnSeries.C (change (algebraMap K L) t)
  obtain ⟨n,hn⟩ : ∃ n, v.coeff n ≠ 0 := by
    by_contra! h
    exact nz (by ext n; exact h n)
  obtain ⟨D,hd⟩ := Module.Projective.exists_dual_ne_zero K hn
  obtain ⟨a,ea⟩ := retract_eval D t A
  obtain ⟨b,eb⟩ := retract_eval D t B
  refine ⟨a,b,?_,?_⟩
  · intro h
    have zero := congrArg (fun s : LaurentSeries K ↦ s.coeff n) (eb.trans h)
    exact hd zero
  · rw [← eb, ← retract_mul, frac, ea]

end OggCES.J0.LaurentEquation

