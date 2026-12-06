import OggCES.UpstreamHeckeCompatibility
import OggCES.UpstreamHeckeClasses
import RationalHeckeAtChar

/-!
# Rational primary torsion on the modular Jacobian

We apply the good-prime Hecke formula on Galois-fixed points to the
rational cuspidal descent theorem at every positive level.
-/

open ModularCurve
namespace OggCES.J0.UpstreamModular

/-- For every positive level and prime at least five, the rational primary
torsion subgroup of the modular Jacobian equals both cuspidal subgroups. -/
theorem three_primary {ℓ : ℕ} [Fact ℓ.Prime] (large : 5 ≤ ℓ) (N : ℕ) [NeZero N] :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P := by
  apply three_primary_of_hecke large
  apply primary_of_hecke_comparison Fact.out
  · intro M _ q hq x k kill
    exact heckeOperatorBar_galois_fixed_primary M q Fact.out (by omega) hq x.val k kill x.property
  · exact fun M _ q _ ↦ rational_hecke_compatible M q

#print axioms three_primary
end OggCES.J0.UpstreamModular
