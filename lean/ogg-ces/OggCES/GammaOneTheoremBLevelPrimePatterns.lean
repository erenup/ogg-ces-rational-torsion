import OggCES.GammaOneLevelPrimeCuspCorrection
import OggCES.GammaOneCompactFourierKummer
import OggCES.GammaOnePrimeGlobalAssembly

/-! # Three Fourier identities equivalent to the level-primary case of Theorem B -/

noncomputable section
namespace OggCES.J1.Cuspidal
open AlgebraicCurve ModularCurve ModularGroup OggCES.J1.HeckeRelation OggCES.J1.Yang

variable (p : ℕ) [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F
local notation "P" => Fourier.pattern p p

/-- Three conditions on the normalized Euler exponents of a nonzero rational
function. Only the geometric order at the zero cusp is needed. -/
def LevelPrimePatternConditions (f : Fˣ) : Prop :=
  (∀ n > 0, p ∣ n → P (.ofMul f) n = 0) ∧
  (∑ i ∈ indices p, (i : ZMod p)^2*P (.ofMul f) i) = 0 ∧
  (∑ i ∈ indices p, P (.ofMul f) i) = 12*((fourierCuspPlace p S).ord (ι f.val) : ZMod p)

private theorem pattern_mul_power (u h : Fˣ) : P (.ofMul (u*h^p)) = P (.ofMul u) := by
  rw [ofMul_mul,ofMul_pow,map_add,map_nsmul]
  funext i
  simp [nsmul_eq_mul]

private theorem order_mod_mul_power (v : GeometricPlace p) (u h : Fˣ) :
    (v.ord (ι (u*h^p).val) : ZMod p) = (v.ord (ι u.val) : ZMod p) := by
  change ((geometricOrderHom v (.ofMul (u*h^p)) : ℤ) : ZMod p) = _
  rw [ofMul_mul,ofMul_pow,map_add,map_nsmul,nsmul_eq_mul]
  simp
  rfl

private theorem pattern_at_zero (f : Fˣ) : P (.ofMul f) 0 = 0 := rfl

omit [Fact p.Prime] in
private theorem order_scalar (w : GeometricPlace p) (c : ℚˣ) :
    geometricOrderHom w (.ofMul (Units.map (algebraMap ℚ F).toMonoidHom c)) = 0 := by
  change w.ord (ι (c.val : F)) = 0
  rw [map_ratCast,← map_ratCast (algebraMap (AlgebraicClosure ℚ) (x1FunctionFieldBar p)) c.val]
  exact ConstantReduction.ord_algebraMap w (by exact_mod_cast c.ne_zero)

/-- A function with p-divisible orders on the open curve X₁(p) is a rational
modular unit times a rational p-th power precisely under the three identities. -/
theorem level_prime_factorization_iff_patterns (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f) :
    (∃ u h : Fˣ, (∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → w.ord (ι u.val) = 0) ∧
      f = u*h^p) ↔ LevelPrimePatternConditions p f := by
  constructor
  · rintro ⟨u,h,unit,rfl⟩
    obtain ⟨multiples,sum⟩ := modular_unit_boundary_pattern large u unit
    unfold LevelPrimePatternConditions
    rw [pattern_mul_power,order_mod_mul_power]
    exact ⟨multiples,modular_unit_square_moment_zero large u unit,sum⟩
  · rintro ⟨multiples,square,first⟩
    obtain ⟨u,unit,off⟩ := (open_function_unit_match_iff large f div).mpr square
    obtain ⟨v,vunit,vpat,infty⟩ := exists_unit_adjusting_infinity large u unit ((infinityPlace p).ord (ι f.val))
    obtain ⟨vmult,vsum⟩ := modular_unit_boundary_pattern large v vunit
    have match_ : P (.ofMul v) = P (.ofMul f) := by
      funext n
      cases n with
      | zero => exact (pattern_at_zero p v).trans (pattern_at_zero p f).symm
      | succ n =>
        by_cases bad : p ∣ n+1
        · exact (vmult _ (Nat.succ_pos n) bad).trans (multiples _ (Nat.succ_pos n) bad).symm
        · exact (congrFun vpat _).trans (off _ (Nat.succ_pos n) bad)
    let Q := f/v
    have quotient (w : GeometricPlace p) : w.ord (ι Q.val) = w.ord (ι f.val)-w.ord (ι v.val) := by
      change geometricOrderHom w (.ofMul (f/v)) = _
      rw [ofMul_div,map_sub]
      rfl
    have qdiv : OpenDivisible p p Q := by
      intro w hw
      rw [quotient,vunit w hw,sub_zero]
      exact div w hw
    have qinfty : (p : ℤ) ∣ (infinityPlace p).ord (ι Q.val) := by rw [quotient]; exact infty
    have hp := (Fact.out : p.Prime)
    have twelve : (12 : ZMod p) ≠ 0 := by
      have two := (Nat.coprime_primes Nat.prime_two hp).mpr (show 2≠p by omega)
      have three := (Nat.coprime_primes Nat.prime_three hp).mpr (show 3≠p by omega)
      exact fun h => hp.coprime_iff_not_dvd.mp ((two.mul_left two).mul_left three).symm ((ZMod.natCast_eq_zero_iff 12 p).mp h)
    rw [match_] at vsum
    have qzero : (p : ℤ) ∣ (fourierCuspPlace p S).ord (ι Q.val) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [quotient,Int.cast_sub,sub_eq_zero]
      exact mul_left_cancel₀ twelve (first.symm.trans vsum)
    have qp : P (.ofMul Q) = 0 := by
      change P (.ofMul (f/v)) = 0
      rw [ofMul_div,map_sub,match_,sub_self]
    obtain ⟨c,h,fac⟩ := (Fourier.pattern_zero_iff_two_cusp_power p p Q qdiv qinfty qzero).mp qp
    let scalar := Units.map (algebraMap ℚ F).toMonoidHom c
    refine ⟨v*scalar,h,fun w hw => ?_,?_⟩
    · change geometricOrderHom w (.ofMul (v*scalar)) = 0
      rw [ofMul_mul,map_add,show geometricOrderHom w (.ofMul v) = 0 from vunit w hw,zero_add]
      exact order_scalar p w c
    · calc
        f = v*Q := (mul_div_cancel v f).symm
        _ = (v*scalar)*h^p := by rw [fac,mul_assoc]

/-- For every prime level, these identities for all open-divisible functions
are equivalent to the *full* torsion equality, including higher p-power torsion. -/
theorem theoremB_iff_level_prime_patterns (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔
      ∀ f : Fˣ, OpenDivisible p p f → LevelPrimePatternConditions p f := by
  have hp := (Fact.out : p.Prime)
  have reduction : AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔ AffineUnitFactorization p p := by
    rw [theoremB_iff_level_primary large,← rationalCuspidalClasses_eq_differences_prime (p:=p) large,
      affine_factorization_iff_saturated p hp.pos,saturated_iff_primary_le _ ((rational_le_geometric p).trans
        (prime_geometricCuspidalClasses_le_torsion large)) hp]
  rw [reduction]
  constructor
  · intro factor f div
    obtain ⟨u,h,nu,nh,fac,unit⟩ := factor f.val f.ne_zero div
    exact (level_prime_factorization_iff_patterns p large f div).mp ⟨Units.mk0 u nu,Units.mk0 h nh,unit,Units.ext fac⟩
  · intro patterns f nf div
    let F' := Units.mk0 f nf
    obtain ⟨u,h,unit,fac⟩ := (level_prime_factorization_iff_patterns p large F' div).mpr (patterns F' div)
    exact ⟨u.val,h.val,u.ne_zero,h.ne_zero,congrArg Units.val fac,unit⟩

end OggCES.J1.Cuspidal

