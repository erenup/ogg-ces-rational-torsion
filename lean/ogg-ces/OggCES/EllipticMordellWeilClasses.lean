import OggCES.EllipticDivisorObstruction
import OggCES.UpstreamCuspidalClasses
import Mathlib.Data.Finsupp.Indicator

/-! # Elliptic divisors in the rational Mordell–Weil group

An affine divisor D gives the rational Jacobian point [D−deg(D)∞].
The formula for its restriction identifies divisibility modulo rational
cuspidal classes with divisibility of D modulo principal affine divisors.
-/

noncomputable section
namespace OggCES.J0.EllipticDivisors

open IsDedekindDomain GlobalTate CompactWeil CompactChart UpstreamModular
  FourierDivisor CubicCharacter CubicDescent TernaryUnits DyadicCharacter
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N
local notation "R" => affineRing ℚ N hn
local notation "K" => field ℚ N hn

/-- The degree-zero rational point [D−deg(D)∞] of the actual Jacobian. -/
def divisorPoint (D : AffinePicard.Div R) : rationalJZero N :=
  let b := extendDegreeZero ℚ N hn D
  (rationalJacobianEquiv N).symm
    ⟨QuotientAddGroup.mk' _ b.val, ⟨b.val, b.property, rfl⟩⟩

private def restriction : rationalJZero N →+ Additive (CommRing.Pic R) :=
  ((classRestriction ℚ N hn).comp (degreeZeroClasses ℚ N hn).subtype).comp
    (rationalJacobianEquiv N).toAddMonoidHom

private theorem restriction_point (D : AffinePicard.Div R) :
    restriction N (divisorPoint N D) = AffinePicard.picardClass R K D := by
  let b := extendDegreeZero ℚ N hn D
  let c : degreeZeroClasses ℚ N hn :=
    ⟨QuotientAddGroup.mk' _ b.val, ⟨b.val, b.property, rfl⟩⟩
  change classRestriction ℚ N hn ((rationalJacobianEquiv N) ((rationalJacobianEquiv N).symm c)).val = _
  rw [(rationalJacobianEquiv N).apply_symm_apply c]
  change classRestriction ℚ N hn ((extendDegreeZero ℚ N hn D).val : classGroup ℚ N hn) = _
  rw [classRestriction, QuotientAddGroup.lift_mk]
  change AffinePicard.picardClass R K (restrict ℚ N hn (extendDegreeZero ℚ N hn D).val) = _
  rw [restrict_extend_degreeZero]

private theorem restriction_cuspidal (x : rationalJZero N) :
    x ∈ rationalCuspidalPoints N ↔ restriction N x = 0 :=
  mem_rationalCuspidalPoints N x

/-- Divisibility of a point modulo C(N) can be tested on the affine divisor
before subtracting its degree at the rational cusp. -/
theorem divisorPoint_divisible_iff (n : ℕ) (D : AffinePicard.Div R) :
    (∃ x : rationalJZero N, divisorPoint N D - n • x ∈ rationalCuspidalPoints N) ↔
      ∃ E f, D = n • E + openDivisor hn f := by
  let A := AffinePicard.picardClass R K
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨E, hE⟩ := AffinePicard.picardClass_surjective R K (restriction N x)
    have eqn := (restriction_cuspidal N _).mp hx
    rw [map_sub, map_nsmul, restriction_point, ← hE] at eqn
    have mem : D - n • E ∈ A.ker := by
      change A (D - n • E) = 0
      rw [map_sub, map_nsmul]
      exact eqn
    rw [show A.ker = (openDivisor hn).range from AffinePicard.fourier_kernel hn] at mem
    obtain ⟨f, hf⟩ := mem
    exact ⟨E, f, by rw [hf]; abel⟩
  · rintro ⟨E, f, rfl⟩
    refine ⟨divisorPoint N E, (restriction_cuspidal N _).mpr ?_⟩
    have hf : openDivisor hn f ∈ A.ker := by
      rw [show A.ker = (openDivisor hn).range from AffinePicard.fourier_kernel hn]
      exact ⟨f, rfl⟩
    rw [map_sub, map_nsmul, restriction_point, restriction_point, map_add, map_nsmul, AddMonoidHom.mem_ker.mp hf]
    simp

/-- At odd level, a nonempty proper rational set of order-two elliptic points
gives a point outside 2 J₀(N)(ℚ) + C(N). Rational closed places encode
Galois orbits; their degrees supply the multiplicity to subtract at ∞. -/
theorem odd_elliptic_subset_mordell_weil (odd : Odd N) (S : Finset (HeightOneSpectrum R))
    (elliptic : ∀ v ∈ S, openDivisor hn (jMinus1728 N) v = 1)
    (nonempty : S.Nonempty)
    (proper : ∃ w, openDivisor hn (jMinus1728 N) w = 1 ∧ w ∉ S) :
    ¬∃ x : rationalJZero N,
      divisorPoint N (Finsupp.indicator S fun _ _ => (1 : ℤ)) - 2 • x ∈ rationalCuspidalPoints N := by
  classical
  obtain ⟨v, hv⟩ := nonempty
  obtain ⟨w, hw, outside⟩ := proper
  let D := Finsupp.indicator S fun _ _ => (1 : ℤ)
  apply mt (divisorPoint_divisible_iff N 2 D).mp
  apply odd_divisor_obstruction (NeZero.pos N) odd D _ (elliptic v hv) hw
  · rw [show D v = 1 from Finsupp.indicator_of_mem hv _, show D w = 0 from Finsupp.indicator_of_notMem outside _]
    decide
  · intro t ht
    exact Finsupp.indicator_of_notMem (fun h => ht (elliptic t h)) _

/-- At a level supported on primes 1 modulo 3, an elliptic divisor with
nonconstant coefficients modulo 3 has class outside 3 J₀(N)(ℚ) + C(N). -/
theorem cubic_elliptic_mordell_weil (good : GoodFactors N) (D : AffinePicard.Div R)
    (supp : ∀ t, openDivisor hn (jUnit N) t ≠ 1 → D t = 0)
    {v w : HeightOneSpectrum R}
    (hv : openDivisor hn (jUnit N) v = 1) (hw : openDivisor hn (jUnit N) w = 1)
    (different : ¬(3 : ℤ) ∣ D v - D w) :
    ¬∃ x : rationalJZero N, divisorPoint N D - 3 • x ∈ rationalCuspidalPoints N :=
  mt (divisorPoint_divisible_iff N 3 D).mp
    (cubic_divisor_obstruction (NeZero.pos N) good D supp hv hw different)

end OggCES.J0.EllipticDivisors

