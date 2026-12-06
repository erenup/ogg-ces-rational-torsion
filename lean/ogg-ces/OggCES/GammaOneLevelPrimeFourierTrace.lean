import OggCES.GammaOneLevelPrimeDiamondNorm
import OggCES.GammaOneLevelPrimeResidueTrace
import OggCES.GammaOneTheoremBLevelPrimePatterns

/-! # The zero-cusp identity for all open-divisible functions on X₁(p) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve ModularGroup OggCES.J1.HeckeRelation
variable (p : ℕ) [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F
local notation "P" => Fourier.pattern p p

/-- Difference between the residue sum and twelve times the order at zero. -/
private def residueDefect : Additive Fˣ →+ ZMod p where
  toFun x := (∑ i ∈ indices p, P x i) - 12*(Yang.geometricOrderHom (fourierCuspPlace p S) x : ZMod p)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add,Pi.add_apply,Finset.sum_add_distrib,Int.cast_add,mul_add]
    abel

/-- For functions whose open divisor is p-divisible, the sum of the Euler
exponents at the signed nonzero residues is determined by the zero cusp. -/
theorem residue_sum_eq_zero_cusp_order (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f) :
    (∑ i ∈ indices p, P (.ofMul f) i) = 12*((fourierCuspPlace p S).ord (ι f.val) : ZMod p) := by
  classical
  let δ := residueDefect p
  have invariant (a : (ZMod p)ˣ) : δ (.ofMul (translate p a⁻¹ f)) = δ (.ofMul f) := by
    change (∑ i ∈ indices p, P (.ofMul (translate p a⁻¹ f)) i) -
      12*((fourierCuspPlace p S).ord (ι (translate p a⁻¹ f).val) : ZMod p) = _
    rw [residue_sum_diamond p large f div a⁻¹,zero_order_diamond p large f a⁻¹]
    rfl
  have trace : δ (.ofMul (fullDiamondProduct p f)) = Fintype.card (ZMod p)ˣ • δ (.ofMul f) := by
    change δ (.ofMul (∏ a : (ZMod p)ˣ, translate p a⁻¹ f)) = _
    rw [ofMul_prod,map_sum]
    simp only [invariant,Finset.sum_const,Finset.card_univ]
  obtain ⟨u,h,unit,fac⟩ := fullDiamondProduct_factor p large f div
  have unit_zero : δ (.ofMul u) = 0 := sub_eq_zero.mpr (Yang.modular_unit_boundary_pattern large u unit).2
  have vanish : δ (.ofMul (fullDiamondProduct p f)) = 0 := by
    rw [fac,ofMul_mul,ofMul_pow,map_add,map_nsmul,unit_zero,nsmul_eq_mul]
    simp
  have hp := (Fact.out : p.Prime)
  have nonzero : (Fintype.card (ZMod p)ˣ : ZMod p) ≠ 0 := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp,Nat.cast_sub hp.one_le,ZMod.natCast_self,Nat.cast_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  rw [trace,nsmul_eq_mul] at vanish
  exact sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left nonzero)

/-- At prime level, Theorem B including the level-primary subgroup is
equivalent to just the vanishing at the positive multiples of the level and
the vanishing of the quadratic residue moment. -/
theorem theoremB_iff_ramified_patterns (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔
      ∀ f : Fˣ, OpenDivisible p p f →
        (∀ n > 0, p ∣ n → P (.ofMul f) n = 0) ∧
        (∑ i ∈ indices p, (i : ZMod p)^2*P (.ofMul f) i) = 0 := by
  rw [theoremB_iff_level_prime_patterns p large]
  constructor
  · intro h f div
    exact ⟨(h f div).1,(h f div).2.1⟩
  · intro h f div
    exact ⟨(h f div).1,(h f div).2,residue_sum_eq_zero_cusp_order p large f div⟩

end OggCES.J1.Cuspidal

