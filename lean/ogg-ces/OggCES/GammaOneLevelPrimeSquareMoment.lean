import OggCES.GammaOneLevelPrimeSupportedRoot
import OggCES.GammaOneLevelPrimeFourierTrace

/-! # Reduction of the full prime-level torsion equality to one quadratic moment -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve ModularGroup OggCES.J1.HeckeRelation OggCES.J1.Yang
variable (p : ℕ) [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F
local notation "P" => Fourier.pattern p p

/-- For an open-p-divisible function, a vanishing quadratic moment also
forces the vanishing of every Euler exponent at a multiple of p. -/
theorem multiples_vanish_of_square_moment (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f)
    (moment : (∑ i ∈ indices p, (i : ZMod p)^2*P (.ofMul f) i) = 0) :
    ∀ n > 0, p ∣ n → P (.ofMul f) n = 0 := by
  obtain ⟨u,unit,off⟩ := (open_function_unit_match_iff large f div).mpr moment
  obtain ⟨v,vunit,unchanged,infty⟩ := exists_unit_adjusting_infinity large u unit ((infinityPlace p).ord (ι f.val))
  let Q := f/v
  have ord (w : GeometricPlace p) : w.ord (ι Q.val) = w.ord (ι f.val) - w.ord (ι v.val) := by
    change geometricOrderHom w (.ofMul (f/v)) = _
    rw [ofMul_div,map_sub]
    rfl
  have pattern : P (.ofMul Q) = P (.ofMul f) - P (.ofMul v) := by
    change P (.ofMul (f/v)) = _
    rw [ofMul_div,map_sub]
  have qdiv : OpenDivisible p p Q := by
    intro w hw
    simpa only [ord,vunit w hw,sub_zero] using div w hw
  have qo (n : ℕ) (pos : 0<n) (away : ¬p∣n) : P (.ofMul Q) n = 0 := by
    rw [pattern,Pi.sub_apply,unchanged,off n pos away,sub_self]
  have sum : (∑ i ∈ indices p, P (.ofMul Q) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have b := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((p-1)/2) from hi)
    exact qo i b.1 (Nat.not_dvd_of_pos_of_lt b.1 (by omega))
  have hp := (Fact.out : p.Prime)
  have twelve : (12 : ZMod p) ≠ 0 := by
    have two := (Nat.coprime_primes Nat.prime_two hp).mpr (show 2≠p by omega)
    have three := (Nat.coprime_primes Nat.prime_three hp).mpr (show 3≠p by omega)
    exact fun h => hp.coprime_iff_not_dvd.mp ((two.mul_left two).mul_left three).symm ((ZMod.natCast_eq_zero_iff 12 p).mp h)
  have zero : (p : ℤ) ∣ (fourierCuspPlace p S).ord (ι Q.val) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp ((residue_sum_eq_zero_cusp_order p large Q qdiv).symm.trans sum)).resolve_left twelve)
  have inf : (p : ℤ) ∣ (infinityPlace p).ord (ι Q.val) := by rw [ord]; exact infty
  have root := PrincipalCharacter.prime_supported_level_tower_radical large Q qdiv qo
  obtain ⟨h,c,hc,fac⟩ := Fourier.rational_factor_of_two_cusp_orders p hp.pos Q root inf zero
  have qzero := (Fourier.pattern_zero_iff_two_cusp_power p p Q qdiv inf zero).mpr
    ⟨Units.mk0 c hc,h,Units.ext fac⟩
  intro n pos bad
  have eqn := congrFun qzero n
  rw [pattern,Pi.sub_apply,(modular_unit_boundary_pattern large v vunit).1 n pos bad,sub_zero] at eqn
  exact eqn

/-- At every prime p ≥ 5, including the higher p-power torsion, Theorem B
at p is equivalent to a single identity among the first (p−1)/2 exponents. -/
theorem theoremB_iff_quadratic_moment (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔
      ∀ f : Fˣ, OpenDivisible p p f →
        (∑ i ∈ indices p, (i : ZMod p)^2*P (.ofMul f) i) = 0 := by
  rw [theoremB_iff_ramified_patterns p large]
  constructor
  · intro all f div
    exact (all f div).2
  · intro all f div
    exact ⟨multiples_vanish_of_square_moment p large f div (all f div),all f div⟩

end OggCES.J1.Cuspidal

