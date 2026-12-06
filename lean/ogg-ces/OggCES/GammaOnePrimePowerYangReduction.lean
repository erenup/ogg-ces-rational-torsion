import OggCES.GammaOneYangBoundarySpan
import OggCES.GammaOnePrimeAwayPrimary

/-! # Prime-power descent from the number of rational cusp coordinates -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.Yang OggCES.J1.HeckeRelation OggCES.J1.Dilation
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/-- The degree-zero invariant boundary admits one integral coordinate per
nonzero residue class modulo sign. -/
def HasCuspCoordinates (N : ℕ) [NeZero N] : Prop :=
  ∃ C : invariantPoleDivisors N →+ (↥(indices N) → ℤ), Function.Injective C

/-- The curve of prime level has these coordinates unconditionally. -/
theorem hasCuspCoordinates_prime (large : 5 ≤ p) : HasCuspCoordinates p :=
  ⟨primeCuspCoordinates p,primeCuspCoordinates_injective p large⟩

/-- Given the rational cusp coordinate bound at the levels from p² through
p^(k+1), the affine factorization holds at the top level for every ℓ ≠ p. -/
theorem prime_power_factorization_of_cusp_coordinates (large : 5 ≤ p) (different : ℓ ≠ p) (k : ℕ)
    (coords : ∀ j < k, HasCuspCoordinates (p^(j+2))) : AffineUnitFactorization (p^(k+1)) ℓ := by
  induction k with
  | zero => simpa only [Nat.zero_add,pow_one] using prime_affine_factorization_away large different
  | succ k ih =>
    have lower := ih (fun j h ↦ coords j (Nat.lt_succ_of_lt h))
    obtain ⟨C,inj⟩ := coords k (Nat.lt_succ_self _)
    have odd := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow (n := k+2)
    have matching : UnitMatchingAway (p^(k+2)) p ℓ := by
      apply unit_matching_of_prime_steps large different (by omega)
      intro r pr good f ord
      let : Fact r.Prime := ⟨pr⟩
      exact hecke_step_of_invariant_boundary good (theta_boundary_of_yang_coordinates good odd C inj) f ord
    have dvd : p ∣ p^(k+1) := dvd_pow_self p (Nat.succ_ne_zero _)
    have big : 3 ≤ p^(k+1) := (by omega : 3 ≤ p).trans (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) dvd)
    simp only [pow_succ' p (k+1)] at matching ⊢
    exact affine_factorization_step dvd big (pow_succ' p (k+1)).symm
      ((Nat.coprime_primes Fact.out Fact.out).mpr different.symm) lower matching

/-- With the same boundary bound, the prime-power Jacobian has the two
primary subgroup equalities and the saturation conclusion of Theorem B′. -/
theorem prime_power_primary_of_cusp_coordinates (large : 5 ≤ p) (different : ℓ ≠ p) (k : ℕ)
    (coords : ∀ j < k, HasCuspCoordinates (p^(j+2))) :
    let N := p^(k+1)
    let P := AddCommGroup.primaryComponent (rationalJOne N) ℓ
    (AddCommGroup.torsion (rationalJOne N) ⊓ P = rationalCuspidalClasses N ⊓ P) ∧
    (rationalCuspidalClasses N ⊓ P = geometricCuspidalClasses N ⊓ P) ∧
    ∀ x : rationalJOne N, ℓ • x ∈ rationalCuspidalClasses N → x ∈ rationalCuspidalClasses N := by
  have fac := prime_power_factorization_of_cusp_coordinates large different k coords
  have pos := (Fact.out : ℓ.Prime).pos
  have sat := cuspidal_saturated_of_affine_factorization _ pos fac
  exact ⟨theoremBPrime_of_affine_factorization _ pos fac,(inf_eq_right.mpr sat.primary_le).trans
    (inf_eq_right.mpr (sat.primary_le.trans (rational_le_geometric _))).symm,sat⟩

end OggCES.J1.Cuspidal

