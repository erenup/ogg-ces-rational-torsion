import OggCES.DyadicOddLevelTheoremA
import OggCES.OpenFactorizationFromPrimary
import OggCES.PrimeLevelTorsionAssembly

/-! # Saturation of the rational cuspidal subgroup at odd levels -/

noncomputable section
namespace OggCES.J0.UpstreamModular

theorem two_saturated_cuspidal_odd (N : ℕ) [NeZero N] (odd : Odd N) :
    OggCES.SaturatedAt (rationalCuspidalPoints N) 2 := by
  obtain ⟨rg, gt⟩ := rational_cuspidal_inclusions N
  exact (OggCES.saturated_iff_primary_le _ (rg.trans gt) Nat.prime_two).mpr
    ((open_factorization_iff_primary Nat.prime_two).mp (DyadicCharacter.dyadic_factorization_odd (NeZero.pos N) odd))

/-- At odd levels the full rational torsion equality is equivalent to the
remaining ternary saturation statement on the actual Jacobian. -/
theorem theoremA_odd_iff_three_saturated (N : ℕ) [NeZero N] (odd : Odd N) :
    (AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N) ↔ OggCES.SaturatedAt (rationalCuspidalPoints N) 3 := by
  have prime : Nat.Prime 3 := by decide
  obtain ⟨rg, gt⟩ := rational_cuspidal_inclusions N
  rw [OggCES.saturated_iff_primary_le _ (rg.trans gt) prime, ← open_factorization_iff_primary prime]
  constructor
  · rintro ⟨g, r⟩
    apply (open_factorization_iff_primary prime).mpr
    rintro x ⟨k, hk⟩
    rw [← r, ← g]
    exact (AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3^k, pow_pos prime.pos _, hk⟩)
  · exact theoremA_of_two_three_factorizations N (DyadicCharacter.dyadic_factorization_odd (NeZero.pos N) odd)

end OggCES.J0.UpstreamModular

