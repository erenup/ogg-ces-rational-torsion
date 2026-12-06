import OggCES.GammaOneLevelPrimaryQuotient
import OggCES.LevelPrimaryWeightCriterion

/-! # Residual even characters in the remaining part of Theorem B -/

namespace OggCES.J1.Cuspidal

/-- At every prime level p ≥ 5 it suffices to rule out order-p classes of
weights 2,4,…,p−3 in rational p-primary torsion modulo rational cusp
differences. The assertion includes failure of saturation at any p-power order. -/
theorem theoremB_iff_no_residual_even_weight (p : ℕ) [Fact p.Prime] (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔
    ¬ ∃ i : ℕ, 0 < i ∧ i < p-1 ∧ Even i ∧
      ∃ y : levelPrimaryQuotient p, y ≠ 0 ∧ addOrderOf y = p ∧
        ∀ d : (ZMod p)ˣ, levelQuotientDiamond p d y = ((d : ZMod p)^i).val • y := by
  classical
  have logic (A : Type) [Zero A] : (∀ z : A, z=0) ↔ ¬∃ z : A, z≠0 := by simp only [not_exists,not_not]
  exact (theoremB_iff_levelQuotient_zero p large).trans ((logic (levelPrimaryQuotient p)).trans (not_congr
    (Diamond.nonzero_primary_iff_even_weight (G:=levelPrimaryQuotient p) large (levelQuotientDiamond p)
      (levelPrimaryQuotient_primary p) (levelQuotientDiamond_sign p) (levelQuotientDiamond_trace p large))))

end OggCES.J1.Cuspidal
