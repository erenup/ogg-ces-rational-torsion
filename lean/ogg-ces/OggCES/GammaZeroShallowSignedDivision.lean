import OggCES.GammaZeroAtkinLehnerRational
import OggCES.TheoremAAllLevels
import RationalHeckeAtChar

/-! # The remaining ternary saturation problem at shallow levels in Theorem A -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open ModularCurve UpstreamModular

/-- A single division by three inside the rational three-primary subgroup.
The representatives have fixed Atkin–Lehner signs and all good Eisenstein
eigenvalues. The subgroup being divided is the actual rational cuspidal group. -/
def SignedCuspidalDivision (N : ℕ) [NeZero N] : Prop :=
  ∀ x ∈ AddCommGroup.primaryComponent (rationalJZero N) 3,
    (3 : ℕ) • x ∈ rationalCuspidalPoints N →
    (∀ p : exactPrimes N, rationalOperator N p x = x ∨ rationalOperator N p x = -x) →
    (∀ q : Nat.Primes, ¬(q : ℕ) ∣ N → heckeOperatorBar N q x.val = ((q : ℕ)+1) • x.val) →
    x ∈ rationalCuspidalPoints N

/-- No hypothesis about the index of an Eisenstein ideal is needed for this
equivalence. Induction on the exponent reduces the containment to one division. -/
theorem three_primary_le_iff_signed_cuspidal_division (N : ℕ) [NeZero N] :
    AddCommGroup.primaryComponent (rationalJZero N) 3 ≤ rationalCuspidalPoints N ↔ SignedCuspidalDivision N := by
  constructor
  · exact fun all _ hx _ _ _ => all hx
  intro test
  apply (primary_le_iff_joint_signs N 3 (by decide) _).mpr
  intro x hx signs
  obtain ⟨k, kill⟩ := hx
  induction k generalizing x with
  | zero =>
    have eqn : x = 0 := by simpa only [pow_zero, one_smul] using kill
    exact eqn ▸ (rationalCuspidalPoints N).zero_mem
  | succ k ih =>
    apply test x ⟨k+1, kill⟩ _ signs
    · intro q good
      exact heckeOperatorBar_galois_fixed_primary N q Nat.prime_three (by decide) good x.val
        (k+1) (congrArg (rationalJZero N).subtype kill) x.property
    · apply ih ((3 : ℕ) • x)
      · intro p
        rcases signs p with plus | minus
        · exact Or.inl (by rw [map_nsmul, plus])
        · exact Or.inr (by rw [map_nsmul, minus]; abel)
      · rwa [← mul_smul, ← pow_succ]

/-- The full, all-level equality in Theorem A is equivalent to the signed
one-step division test only at shallow levels with an inert prime factor. -/
theorem theoremA_iff_shallow_signed_cuspidal_division :
    (∀ (N : ℕ) [NeZero N], AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N) ↔
    ∀ (N : ℕ) [NeZero N], ¬9 ∣ N → (∃ r : ℕ, r.Prime ∧ r ∣ N ∧ (r : ZMod 3) = 2) →
      SignedCuspidalDivision N := by
  constructor
  · intro all N _ _ _
    apply (three_primary_le_iff_signed_cuspidal_division N).mp
    rw [← (all N).2, ← (all N).1]
    rintro x ⟨k, hk⟩
    exact (AddCommGroup.mem_torsion x).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3^k, pow_pos (by decide) k, hk⟩)
  · intro division
    exact theoremA (fun N _ shallow inert =>
      (three_primary_le_iff_signed_cuspidal_division N).mpr (division N shallow inert))

end OggCES.J0.AtkinLehnerSigns

