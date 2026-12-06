import OggCES.DyadicAllLevelsTheoremA
import OggCES.OpenFactorizationFromPrimary

/-! # Rational modular-unit factorization on X₀(N) away from the prime three -/

namespace OggCES.J0.UpstreamModular

/-- Theorem C(i) and C(iii) for every positive level. Every nonzero rational
function whose open divisor is divisible by ℓ is a rational modular unit
times an ℓ-th power in the same function field. -/
theorem open_factorization_away_three {ℓ : ℕ} [Fact ℓ.Prime] (away : ℓ ≠ 3)
    (N : ℕ) [NeZero N] :
    OggCES.UnitFactorization (FourierDivisor.openDivisor (NeZero.ne N)) ℓ := by
  apply (open_factorization_iff_primary (Fact.out : ℓ.Prime)).mpr
  intro x hx
  obtain ⟨k, hk⟩ := hx
  have tors : x ∈ AddCommGroup.torsion (rationalJZero N) :=
    (AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨ℓ ^ k, pow_pos (Fact.out : ℓ.Prime).pos k, hk⟩)
  have mem : x ∈ AddCommGroup.torsion (rationalJZero N) ⊓
      AddCommGroup.primaryComponent (rationalJZero N) ℓ := ⟨tors, ⟨k, hk⟩⟩
  obtain ⟨geom, rat⟩ := primary_equalities_away_three away N
  rw [geom, rat] at mem
  exact mem.1

end OggCES.J0.UpstreamModular
