import OggCES.GammaOnePrimeAwayPrimary
import OggCES.GammaOnePrimeGeometricCuspidal
import OggCES.PrimaryAssembly

/-! # The integral prime-level assertion and its level-prime component -/

noncomputable section
namespace OggCES.J1.Cuspidal

open ModularCurve
variable {p : ℕ} [Fact p.Prime]

/-- At prime level, Theorem B is equivalent to its p-primary containment
alone. This is exactly the remaining case for which the paper invokes Ohta. -/
theorem theoremB_iff_level_primary (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔
      AddCommGroup.primaryComponent (rationalJOne p) p ≤ rationalCuspDifferences p := by
  constructor
  · rintro eqn x ⟨k,hk⟩
    rw [← eqn]
    exact (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨p^k,pow_pos (Fact.out : p.Prime).pos _,hk⟩)
  · intro level
    apply le_antisymm _ ((differences_le_rational p).trans
      ((rational_le_geometric p).trans (prime_geometricCuspidalClasses_le_torsion large)))
    apply OggCES.torsion_le_of_primary_le
    intro ℓ prime
    by_cases same : ℓ = p
    · exact same ▸ level
    let : Fact ℓ.Prime := ⟨prime⟩
    have sat := cuspidal_saturated_of_affine_factorization p prime.pos (prime_affine_factorization_away large same)
    rw [← rationalCuspidalClasses_eq_differences_prime (p:=p) large]
    exact sat.primary_le

/-- With the p-primary containment, all four groups in the paper's
prime-level corollary coincide in the Jacobian of the actual curve. -/
theorem prime_all_cuspidal_groups_of_level_primary (large : 5 ≤ p)
    (level : AddCommGroup.primaryComponent (rationalJOne p) p ≤ rationalCuspDifferences p) :
    rationalCuspDifferences p = rationalCuspidalClasses p ∧
    rationalCuspidalClasses p = geometricCuspidalClasses p ∧
    geometricCuspidalClasses p = AddCommGroup.torsion (rationalJOne p) := by
  have tors := (theoremB_iff_level_primary large).mpr level
  have rat := rationalCuspidalClasses_eq_differences_prime (p:=p) large
  have geom := prime_geometricCuspidalClasses_le_torsion large
  exact ⟨rat.symm,le_antisymm (rational_le_geometric p) (by rw [rat,← tors]; exact geom),
    le_antisymm geom (by rw [tors]; exact (differences_le_rational p).trans (rational_le_geometric p))⟩

end OggCES.J1.Cuspidal

