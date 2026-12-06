import OggCES.TernarySingleThreeBase

/-! # The cubic factorization for levels admitting elliptic points of order three -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor LargePrime PadicDisc

/-- The cubic factorization when three divides the level exactly once and
every other prime factor is one modulo three. -/
theorem cubic_factorization_three_good {D : ℕ} (dp : 0<D) (good : GoodFactors D) :
    OggCES.UnitFactorization (openDivisor (Nat.mul_pos (by decide : 0<3) dp).ne') 3 := by
  intro f E he
  refine splits_by_depletion (b:=3) (by decide) (fun D hp good ↦ ⟨single_depth good,three_good_index hp good⟩)
    (fun _ hp good ↦ splits_depleted_three_base hp good) D 1 D (3*D)
    (Nat.mul_one D).symm rfl (Nat.mul_pos (by decide) dp) good f ⟨E,he⟩ ?_
  exact fun r hr h ↦ (hr.not_dvd_one h).elim

/-- The N_c case of Theorem C(ii), including arbitrary multiplicities of
the primes congruent to one modulo three. -/
theorem cubic_factorization_nc {N : ℕ} (pos : 0<N) (depth : ¬9 ∣ N)
    (factors : ∀ q, q.Prime → q ∣ N → q ≠ 3 → (q : ZMod 3) = 1) :
    OggCES.UnitFactorization (openDivisor pos.ne') 3 := by
  by_cases dv : 3 ∣ N
  · obtain ⟨D,rfl⟩ := dv
    have nt : ¬3 ∣ D := fun h ↦ depth (show 9 ∣ 3*D from Nat.mul_dvd_mul_left 3 h)
    exact cubic_factorization_three_good (Nat.pos_of_mul_pos_left pos)
      (fun q hq dq ↦ factors q hq (dq.trans (dvd_mul_left D 3)) (fun e ↦ nt (e ▸ dq)))
  · exact cubic_factorization_good pos (fun q hq dq ↦ factors q hq dq (fun e ↦ dv (e ▸ dq)))

end OggCES.J0.TernaryUnits
