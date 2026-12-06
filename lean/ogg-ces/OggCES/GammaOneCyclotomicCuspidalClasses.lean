import OggCES.CuspidalDivisorAverage
import OggCES.CuspidalPrimaryExponent
import OggCES.GammaZeroCyclotomicCusps
import OggCES.GammaOnePrimePowerAwayPrimary
import OggCES.GammaOnePrimeGlobalAssembly

/-! # Rational points of geometric cuspidal groups at prime and prime-power level -/

noncomputable section
namespace OggCES.J1.Cuspidal
open AlgebraicCurve ModularCurve

/-- At arbitrary level, φ(N) times a rational point with a geometric
cuspidal representative has an invariant cuspidal representative. -/
theorem totient_nsmul_mem_rationalCuspidalClasses (N : ℕ) [NeZero N] (x : rationalJOne N)
    (hx : x ∈ geometricCuspidalClasses N) : N.totient • x ∈ rationalCuspidalClasses N := by
  obtain ⟨D, support, repr⟩ := hx
  change Pic0.mk D = x.val at repr
  obtain ⟨B, supported, fixed, rep⟩ := OggCES.exists_invariant_cuspidal_multiple
    (geometricJ N) (arithmeticGalois (x1FunctionField N)) (cuspDeterminant N) (cuspDeterminant_surjective N)
    (geometricJ_fixed N) (fun h v hv => cusp_action_eq_of_determinant_eq N h v hv) D support
    (fun σ => by rw [repr]; exact x.property σ)
  refine ⟨⟨B, supported, fixed⟩, Subtype.ext ?_⟩
  change Pic0.mk B = N.totient • x.val
  simpa only [ZMod.card_units_eq_totient, repr] using rep

/-- At every odd level, a rational point represented by a geometric cuspidal
divisor is torsion. This uses the Yang units for invariant divisors and the
finite cyclotomic action for descent. -/
theorem geometricCuspidalClasses_le_torsion_of_odd (N : ℕ) [NeZero N] (odd : Odd N) :
    geometricCuspidalClasses N ≤ AddCommGroup.torsion (rationalJOne N) := by
  intro x hx
  obtain ⟨B, rep⟩ := totient_nsmul_mem_rationalCuspidalClasses N x hx
  have classEq : Pic0.mk B.val = N.totient • x.val := congrArg (rationalJOne N).subtype rep
  obtain ⟨n, pos, eqn⟩ := (invariant_cuspidal_torsion_odd odd B).exists_nsmul_eq_zero
  apply (AddCommGroup.mem_torsion x).mpr
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨n*N.totient, Nat.mul_pos pos (Nat.totient_pos.mpr (NeZero.pos N)), Subtype.ext ?_⟩
  change (n*N.totient) • x.val = 0
  rwa [mul_smul, ← classEq]

set_option maxHeartbeats 1100000 in
/-- At level pᵃ, the discrepancy between rational geometric cuspidal
classes and invariant cuspidal representatives is killed by p^(a−1). -/
theorem prime_power_multiple_mem_rationalCuspidalClasses {p : ℕ} [Fact p.Prime]
    (large : 5 ≤ p) (a : ℕ) (x : rationalJOne (p^(a+1))) (hx : x ∈ geometricCuspidalClasses (p^(a+1))) :
    p^a • x ∈ rationalCuspidalClasses (p^(a+1)) := by
  have prime : p.Prime := Fact.out
  have cop : p.Coprime (p-1) := (Nat.coprime_self_sub_right (by omega : 1 ≤ p)).mpr (Nat.coprime_one_right _)
  refine OggCES.nsmul_mem_of_primary_containment (geometricCuspidalClasses (p^(a+1))) (rationalCuspidalClasses (p^(a+1)))
    (p := p) (m := p^a) (c := p-1) cop
    (geometricCuspidalClasses_le_torsion_of_odd (p^(a+1)) ((prime.odd_of_ne_two (by omega)).pow)) ?_ ?_ hx
  · intro y hy
    rw [← Nat.totient_prime_pow_succ prime]
    exact totient_nsmul_mem_rationalCuspidalClasses _ y hy
  · intro r hr ne
    let : Fact r.Prime := ⟨hr⟩
    rw [← (prime_power_primary_cuspidal_and_saturation (p := p) (ℓ := r) (a := a+1) large (by omega) ne).2.1]
    exact inf_le_left

/-- At every prime level p≥5, every rational point of the geometric
cuspidal subgroup is an integral sum of differences of rational cusps. -/
theorem prime_geometricCuspidalClasses_eq_differences {p : ℕ} [Fact p.Prime] (large : 5 ≤ p) :
    geometricCuspidalClasses p = rationalCuspDifferences p := by
  rw [← rationalCuspidalClasses_eq_differences_prime large]
  apply le_antisymm _ (rational_le_geometric p)
  have transport {L : ℕ} [NeZero L] (eqn : L = p) (h : geometricCuspidalClasses L ≤ rationalCuspidalClasses L) :
      geometricCuspidalClasses p ≤ rationalCuspidalClasses p := by
    subst L
    exact h
  apply transport (L := p^(0+1)) (by simp)
  intro y hy
  simpa only [pow_zero, one_smul] using prime_power_multiple_mem_rationalCuspidalClasses (p := p) large 0 y hy

/-- Ohta’s remaining p-primary assertion can equivalently be stated purely
in terms of support on the geometric cusps. -/
theorem theoremB_iff_level_primary_geometric {p : ℕ} [Fact p.Prime] (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔
      AddCommGroup.primaryComponent (rationalJOne p) p ≤ geometricCuspidalClasses p := by
  rw [prime_geometricCuspidalClasses_eq_differences large]
  exact theoremB_iff_level_primary large

end OggCES.J1.Cuspidal
