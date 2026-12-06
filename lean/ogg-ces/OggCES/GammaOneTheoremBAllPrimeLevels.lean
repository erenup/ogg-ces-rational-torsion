import OggCES.GammaOneLevelSquareUnitPattern
import OggCES.GammaOneLevelPrimeSingleResidue
import OggCES.GammaOneLevelSquareTranslation
import OggCES.GammaOneLevelPrimeTranslationOrder
import OggCES.GammaOneLevelPrimeSquareMoment

/-! # The rational torsion subgroup of J₁(p) at every prime level p ≥ 5 -/

noncomputable section
namespace OggCES.J1.Cuspidal
open AlgebraicCurve ModularCurve ModularGroup OggCES.J0 CongruenceFourier
open OggCES.J1.HeckeRelation OggCES.J1.Dilation OggCES.J1.Yang OggCES.J1.PrincipalCharacter

variable {p : ℕ} [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "L" => p*p
local notation "P" => Fourier.pattern p p

private theorem quotient_order {N : ℕ} [NeZero N] (w : GeometricPlace N) (g u : (x1FunctionField N)ˣ)
    (b a : ℕ) : w.ord (rationalFunctionHom (x1FunctionField N) (g^b/u^a).val) =
      (b:ℤ)*w.ord (rationalFunctionHom (x1FunctionField N) g.val) -
      (a:ℤ)*w.ord (rationalFunctionHom (x1FunctionField N) u.val) := by
  change geometricOrderHom (N:=N) w (.ofMul (g^b/u^a)) = _
  rw [ofMul_div,ofMul_pow,ofMul_pow,map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  rfl

private theorem power_in_dilated_tower {r N : ℕ} [NeZero N] [NeZero (r*N)]
    (hr : 0<r) (m : ℕ) (x : (x1FunctionField N)ˣ) (y : (x1FunctionField (r*N))ˣ)
    (eqn : y^m = Units.map (dilationPull hr).toMonoidHom x) :
    (Fourier.towerEmbedding (r*N) y.val).val^m = towerMultiply hr (Fourier.towerEmbedding N x.val).val := by
  let θ := (slashFixed _).subtype.comp (Fourier.towerEmbedding (r*N))
  have raw := congrArg Units.val eqn
  rw [Units.val_pow_eq_pow_val] at raw
  exact (map_pow θ y.val m).symm.trans ((congrArg θ raw).trans (dilationPull_tower hr x.val))

set_option maxHeartbeats 1200000 in
/-- The quadratic moment of the normalized Euler exponents vanishes in the
level characteristic. The single residual Yang factor is detected at p²
by bounding the order of the translation in a congruence root character. -/
theorem level_prime_quadratic_moment_zero (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f) :
    (∑ i ∈ indices p, (i : ZMod p)^2*P (.ofMul f) i) = 0 := by
  let m := ∑ i ∈ indices p, (i : ZMod p)^2*P (.ofMul f) i
  let a := m.val
  have aval : (a : ZMod p) = m := ZMod.natCast_zmod_val m
  obtain ⟨g,dg,res⟩ := concentrate_at_first_residue large f div
  have values (n : ℕ) (pos : 0<n) (off : ¬p∣n) :
      P (.ofMul g) n = if representative p n=1 then (a : ZMod p) else 0 := by
    rw [aval]
    exact res n pos off
  let hp := (Fact.out : p.Prime).pos
  let pull := Units.map (dilationPull (r:=p) (M:=p) hp).toMonoidHom
  let V := levelSquareUnit large
  let B := levelOneLabelUnit large
  let y := (pull g)^12/V^a
  let x := g^(12*p)/B^a
  have compat : y^p = pull x := by
    change ((pull g)^12/V^a)^p = pull (g^(12*p)/B^a)
    rw [div_pow,← pow_mul,map_div,map_pow,map_pow,show pull B = V^p from dilation_first_unit large]
    rw [← pow_mul,← pow_mul,Nat.mul_comm a p]
  have highDiv : OpenDivisible L p y := by
    intro w hw
    have pulled := dilationPull_open_divisible (p:=p) (N:=p) (n:=p) g dg w hw
    have eqn := quotient_order (N:=L) w (pull g) V 12 a
    rw [show w.ord (rationalFunctionHom (x1FunctionField L) V.val) = 0 from levelSquareUnit_open large w hw,
      mul_zero,sub_zero] at eqn
    exact eqn ▸ dvd_mul_of_dvd_right pulled _
  have lowDiv : OpenDivisible p (p^2) x := by
    intro w hw
    obtain ⟨k,hk⟩ := dg w hw
    have eqn := quotient_order (N:=p) w g B (12*p) a
    rw [show w.ord (rationalFunctionHom F B.val) = 0 from levelOneLabelUnit_open large w hw,mul_zero,sub_zero,hk] at eqn
    refine ⟨12*k,eqn.trans ?_⟩
    push_cast
    ring
  have supp := corrected_dilation_support large g a values
  have trans := (congruence_radicals_of_pattern L p L (Nat.mul_pos hp hp) y highDiv).2 supp
  let ex := (Fourier.towerEmbedding p x.val).val
  let ey := (Fourier.towerEmbedding L y.val).val
  have high : ey^p=towerMultiply hp ex := power_in_dilated_tower (r:=p) (N:=p) hp p x y compat
  have root := level_prime_power_radical_of_translation (a:=2) large x lowDiv
    (translated_level_square_of_high_root hp ex ey high trans)
  have dvd := Fourier.infinity_dvd_of_level_square_root large x root
  let v := infinityPlace p
  have ord := quotient_order (N:=p) v g B (12*p) a
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dvd
  rw [show (infinityPlace p).ord (rationalFunctionHom _ x.val) = _ from ord] at zero
  push_cast at zero
  have bo : (v.ord (rationalFunctionHom F B.val) : ZMod p) = 6 := levelOneLabelUnit_order large
  rw [bo] at zero
  have hp' := (Fact.out : p.Prime)
  have six : (6 : ZMod p) ≠ 0 := by
    have h2 := (Nat.coprime_primes Nat.prime_two hp').mpr (show 2≠p by omega)
    have h3 := (Nat.coprime_primes Nat.prime_three hp').mpr (show 3≠p by omega)
    exact fun h => hp'.coprime_iff_not_dvd.mp (h2.mul_left h3).symm ((ZMod.natCast_eq_zero_iff 6 p).mp h)
  have az : (a : ZMod p)*6 = 0 := by simpa using zero
  exact aval.symm.trans ((mul_eq_zero.mp az).resolve_right six)

/-- Theorem B for the actual rational Jacobian and the subgroup generated
by differences of rational cusps. Includes the entire p-primary subgroup. -/
theorem theoremB_all_prime_levels (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p :=
  (theoremB_iff_quadratic_moment p large).mpr (level_prime_quadratic_moment_zero large)

/-- The prime-level corollary identifying the four cuspidal and torsion
subgroups on the rational Jacobian. -/
theorem prime_all_cuspidal_groups (large : 5 ≤ p) :
    rationalCuspDifferences p = rationalCuspidalClasses p ∧
    rationalCuspidalClasses p = geometricCuspidalClasses p ∧
    geometricCuspidalClasses p = AddCommGroup.torsion (rationalJOne p) :=
  prime_all_cuspidal_groups_of_level_primary large ((theoremB_iff_level_primary large).mp (theoremB_all_prime_levels large))

end OggCES.J1.Cuspidal

