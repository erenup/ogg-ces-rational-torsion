import OggCES.GammaZeroCuspidalOrbitAverage
import OggCES.CuspidalPrimaryExponent
import OggCES.DyadicAllLevelsTheoremA
import OggCES.CubicInertTotient

/-! # The three-part of the cyclotomic obstruction to cuspidal descent -/

noncomputable section
namespace OggCES.J0.UpstreamModular

/-- The quotient C_N(ℚ)/C(N) is killed by the three-part of φ(N), at every level. -/
theorem three_part_totient_nsmul_mem_rationalCuspidalPoints (N : ℕ) [NeZero N]
    (x : rationalJZero N) (hx : x ∈ geometricCuspidalPoints N) :
    (3 ^ N.totient.factorization 3) • x ∈ rationalCuspidalPoints N := by
  refine OggCES.nsmul_mem_of_primary_containment (geometricCuspidalPoints N) (rationalCuspidalPoints N)
    (p := 3) (c := ordCompl[3] N.totient) (Nat.coprime_ordCompl Nat.prime_three (NeZero.ne N.totient))
    (rational_cuspidal_inclusions N).2 ?_ ?_ hx
  · intro y hy
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact totient_nsmul_mem_rationalCuspidalPoints N y hy
  · intro r prime ne
    let : Fact r.Prime := ⟨prime⟩
    rw [(primary_equalities_away_three ne N).2]
    exact inf_le_left

/-- If three does not divide φ(N), all rational points of the geometric
cuspidal subgroup have rational cuspidal divisor representatives. -/
theorem cuspidal_groups_eq_of_three_not_dvd_totient (N : ℕ) [NeZero N] (away : ¬3 ∣ N.totient) :
    geometricCuspidalPoints N = rationalCuspidalPoints N := by
  apply le_antisymm _ (rational_cuspidal_inclusions N).1
  intro x hx
  simpa only [Nat.factorization_eq_zero_of_not_dvd away, pow_zero, one_smul] using
    three_part_totient_nsmul_mem_rationalCuspidalPoints N x hx

/-- Arbitrarily many inert prime factors, with arbitrary multiplicities, are
allowed, and the level may also contain a single factor of three. -/
theorem cuspidal_groups_eq_inert_levels (M : ℕ) [NeZero M]
    (inert : ∀ p : ℕ, p.Prime → p ∣ M → (p : ZMod 3) = 2) :
    geometricCuspidalPoints M = rationalCuspidalPoints M ∧
      geometricCuspidalPoints (3*M) = rationalCuspidalPoints (3*M) := by
  obtain ⟨cop, φcop⟩ := CubicDescent.inert_totient inert
  have away := Nat.prime_three.coprime_iff_not_dvd.mp φcop.symm
  refine ⟨cuspidal_groups_eq_of_three_not_dvd_totient M away,
    cuspidal_groups_eq_of_three_not_dvd_totient (3*M) ?_⟩
  rw [Nat.totient_mul cop, Nat.totient_prime Nat.prime_three]
  exact fun d => (Nat.prime_three.dvd_mul.mp d).elim (by decide) away

end OggCES.J0.UpstreamModular
