import OggCES.SplitPrimeEtaUnit
import OggCES.QuadraticUnitWitness

/-! # Detecting the tame quadratic multiplier of the sharp eta unit -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter
  PadicDisc LargePrime

/-- The square root of the manuscript's unit (η(z)/η(pz))⁶ supplies the
nontrivial tame multiplier at a prime congruent to one modulo four. -/
theorem split_prime_quadratic_witness {p : ℕ} (prime : p.Prime) (res : p%4=1) :
    ∃ (u : Functions p) (y : tower) (e : ℕ) (χ : (ZMod p)ˣ →* towerˣ),
      RationalUnit.RepresentsUnit u (fun z ↦ etaRatio p z^6) ∧ openDivisor prime.ne_zero u=0 ∧ rationalFourierPattern 2 p u=0 ∧ y^2=fieldEmbedding p u.toMul.val ∧ χ≠1 ∧
      (∀ d, χ d^2=1) ∧ ∀ g : Gamma0 p, modularSlash g.val y =
        (signCharacter tower g.val:tower)^e*(χ (diagonalUnit p g):tower)*y := by
  let : Fact p.Prime := ⟨prime⟩
  let : NeZero p := ⟨prime.ne_zero⟩
  obtain ⟨u,rep,unit,ord,zero⟩ := split_sixth_eta_unit prime.pos res
  obtain ⟨y,e,χ,du,zu,py,nt,sq,law⟩ := split_prime_quadratic_witness_of_unit prime res u unit zero
    (nonsquare_of_sixth_eta_order u unit ord)
  exact ⟨u,y,e,χ,rep,du,zu,py,nt,sq,law⟩

end OggCES.J0.DyadicCharacter
