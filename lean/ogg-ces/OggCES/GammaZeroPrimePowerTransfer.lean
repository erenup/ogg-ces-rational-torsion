import OggCES.GammaOneForgetfulJacobian
import OggCES.GammaOnePrimePowerAwayPrimary
import OggCES.GammaZeroOpenFactorization
import OggCES.OddPrimePowerReduction

/-! # The full theorem for J₀ at every prime-power level -/

namespace OggCES.J0.UpstreamModular

open ModularCurve OggCES.J1.Cuspidal FourierDivisor CubicDescent
variable {p : ℕ} [Fact p.Prime]

/-- At an inert prime level, transfer from X₁(p) gives the previously missing
three-primary containment on X₀(p). The cover has degree prime to three. -/
theorem three_primary_inert_prime (large : 5 ≤ p) (inert : (p:ZMod 3)=2) :
    AddCommGroup.primaryComponent (rationalJZero p) 3 ≤ rationalCuspidalPoints p := by
  have hp : p.Prime := Fact.out
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have cop := (inert_totient (K:=p) (fun q hq dq ↦ (Nat.prime_dvd_prime_iff_eq hq hp).mp dq ▸ inert)).2.symm
  apply J1.Forgetful.primary_descent p cop
  exact (cuspidal_saturated_of_affine_factorization p (by decide : 0 < 3)
    (prime_affine_factorization_away (ℓ:=3) large (by omega))).primary_le

private theorem level_congr {L M : ℕ} [NeZero L] [NeZero M] (e : L=M)
    (h : AddCommGroup.torsion (rationalJZero L) = geometricCuspidalPoints L ∧
      geometricCuspidalPoints L = rationalCuspidalPoints L) :
    AddCommGroup.torsion (rationalJZero M) = geometricCuspidalPoints M ∧
      geometricCuspidalPoints M = rationalCuspidalPoints M := by
  subst M
  exact h

/-- The three full subgroups of J₀(pᵃ)(ℚ) are equal at every prime power,
including exponent zero and the level-prime components. -/
theorem theoremA_prime_power (p : ℕ) [Fact p.Prime] (a : ℕ) :
    AddCommGroup.torsion (rationalJZero (p^a)) = geometricCuspidalPoints (p^a) ∧
      geometricCuspidalPoints (p^a) = rationalCuspidalPoints (p^a) := by
  have prime : p.Prime := Fact.out
  by_cases two : p=2
  · subst p
    exact level_congr (L:=3^0*2^a) (by simp only [pow_zero,one_mul]) (theoremA_two_three_levels a 0)
  have odd := prime.odd_of_ne_two two
  apply theoremA_at_odd_prime_power_of_factorizations prime odd (open_factorization_away_three (by decide : 2 ≠ 3) p) _ a
  by_cases inert : (p:ZMod 3)=2
  · have nonthree : p ≠ 3 := fun e ↦ (by decide : ((3:ℕ):ZMod 3) ≠ 2) (e ▸ inert)
    have large : 5 ≤ p := by
      obtain ⟨j,hj⟩ := odd
      have low := prime.two_le
      omega
    exact (open_factorization_iff_primary Nat.prime_three).mpr (three_primary_inert_prime large inert)
  · apply cubic_factorization_without_inert prime.pos
    intro q hq d ne
    have same : q = p := (Nat.prime_dvd_prime_iff_eq hq prime).mp d
    subst q
    have nz : (p:ZMod 3) ≠ 0 := fun z ↦ ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
      ((ZMod.natCast_eq_zero_iff p 3).mp z)).symm
    exact (by decide : ∀ t : ZMod 3, t ≠ 0 → t ≠ 2 → t=1) _ nz inert

/-- Mazur's prime-level torsion conclusion with Ogg's order of the cusp difference. -/
theorem prime_torsion_generator_and_card (p : ℕ) [Fact p.Prime] :
    AddCommGroup.torsion (ModularCurve.Cuspidal.rationalPoints p) =
      AddSubgroup.zmultiples (ModularCurve.Cuspidal.rationalCuspClass p) ∧
    Nat.card (AddCommGroup.torsion (ModularCurve.Cuspidal.rationalPoints p)) =
      (p-1) / Nat.gcd (p-1) 12 := by
  have h : AddCommGroup.torsion (rationalJZero p) = geometricCuspidalPoints p ∧
      geometricCuspidalPoints p = rationalCuspidalPoints p := by
    exact level_congr (pow_one p) (theoremA_prime_power p 1)
  have eqn : AddCommGroup.torsion (ModularCurve.Cuspidal.rationalPoints p) =
      ModularCurve.Cuspidal.rationalClasses p := by
    apply SetLike.ext
    intro x
    exact (SetLike.ext_iff.mp (h.1.trans h.2) x).trans
      (mem_rationalCuspidalPoints_iff_invariant_representative p x)
  exact ⟨eqn.trans (ModularCurve.Cuspidal.rationalClasses_eq_zmultiples p),
    eqn ▸ ModularCurve.Cuspidal.natCard_rationalClasses_of_prime p⟩

/-- The cyclic presentation of the rational torsion at prime level. The chosen
generator in the Jacobian is the difference of the two rational cusps. -/
noncomputable def primeTorsionEquiv (p : ℕ) [Fact p.Prime] :
    AddCommGroup.torsion (ModularCurve.Cuspidal.rationalPoints p) ≃+ ZMod ((p-1) / Nat.gcd (p-1) 12) := by
  let T := AddCommGroup.torsion (ModularCurve.Cuspidal.rationalPoints p)
  obtain ⟨generated,card⟩ := prime_torsion_generator_and_card p
  let g : T := ⟨ModularCurve.Cuspidal.rationalCuspClass p,
    (SetLike.ext_iff.mp generated _).mpr (AddSubgroup.mem_zmultiples _)⟩
  refine (zmodAddEquivOfGenerator (g:=g) ?_ card).symm
  intro z
  obtain ⟨k,eqn⟩ := (SetLike.ext_iff.mp generated z.val).mp z.property
  exact ⟨k,Subtype.ext eqn⟩

end OggCES.J0.UpstreamModular

