import OggCES.DyadicOddLevelKernel
import OggCES.OpenFactorizationFromPrimary

/-! # The binary Euler criterion on the actual Jacobian at every odd level -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open IntegralFourier FourierDivisor LargePrime DyadicCharacter PadicDisc

/-- At every positive odd level the two-primary assertion of Theorem A
holds exactly when the binary Euler pattern of every rational function
with even open divisor is realized by a rational modular unit. -/
theorem dyadic_theoremA_iff_unit_patterns {N : ℕ} [NeZero N] (odd : Odd N) :
    (let J := rationalJZero N
     let P := AddCommGroup.primaryComponent J 2
     AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
       geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P) ↔
    ∀ f : Functions N, Allowed (openDivisor (NeZero.ne N)) 2 f →
      ∃ u : Functions N, openDivisor (NeZero.ne N) u = 0 ∧
        rationalFourierPattern 2 N u = rationalFourierPattern 2 N f := by
  constructor
  · rintro ⟨hg, hr⟩
    have primary : AddCommGroup.primaryComponent (rationalJZero N) 2 ≤ rationalCuspidalPoints N := by
      intro x hx
      obtain ⟨k, hk⟩ := hx
      have tors := (AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨2 ^ k, pow_pos (by decide : 0 < 2) _, hk⟩)
      have mem : x ∈ AddCommGroup.torsion (rationalJZero N) ⊓ AddCommGroup.primaryComponent (rationalJZero N) 2 :=
        ⟨tors, k, hk⟩
      exact ((hg.trans hr) ▸ mem).1
    have fac := (open_factorization_iff_primary Nat.prime_two).mpr primary
    intro f hf
    obtain ⟨D, hD⟩ := hf
    exact (odd_level_splits_iff_realized (NeZero.pos N) odd f ⟨D, hD⟩).mp (fac f D hD)
  · intro realized
    apply primary_equalities_of_open_factorization Nat.prime_two
    intro f D hD
    exact (odd_level_splits_iff_realized (NeZero.pos N) odd f ⟨D, hD⟩).mpr (realized f ⟨D, hD⟩)

end OggCES.J0.UpstreamModular

