import OggCES.GammaOneYangDiamond
import OggCES.GammaOneYangResiduePatterns
import OggCES.GammaOneCompactKummer
import OggCES.GammaOneHeckeQuotient

/-! # Independence of the divisors of the individual Yang units -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation
open Additive

variable {N : ℕ} [NeZero N]
local notation "F" => x1FunctionField N
local notation "ι" => rationalFunctionHom F

/-- The order of a nonzero rational function at a geometric place, as an additive map. -/
def geometricOrderHom (v : GeometricPlace N) : Additive Fˣ →+ ℤ where
  toFun f := v.ord (ι f.toMul.val)
  map_zero' := by change v.ord (ι 1) = 0; rw [map_one,v.ord_one]
  map_add' f g := by
    change v.ord (ι (f.toMul.val*g.toMul.val)) = _
    rw [map_mul,v.ord_mul ((map_ne_zero ι).mpr f.toMul.ne_zero) ((map_ne_zero ι).mpr g.toMul.ne_zero)]

/-- The single powered factor E_a^(12N), indexed by the chosen representatives. -/
def basisUnit (odd : Odd N) (a : ↥(indices N)) : Fˣ :=
  rationalFunction N odd (singlePower N a.val) (singlePower_lattice a.property)

/-- Evaluating the Euler patterns at the representative indices gives a diagonal
matrix with diagonal 12N, over every prime coefficient field. -/
theorem basisUnit_pattern (odd : Odd N) (a i : ↥(indices N)) (ℓ : ℕ) [Fact ℓ.Prime] :
    Fourier.pattern N ℓ (.ofMul (basisUnit odd a)) i.val =
      if i = a then (12*(N:ZMod ℓ)) else 0 := by
  have hi := Finset.mem_Icc.mp (show i.val ∈ Finset.Icc 1 ((N-1)/2) from i.property)
  have lt : i.val < N := by omega
  have r : representative N i.val = i.val := by
    rw [representative,Nat.mod_eq_of_lt lt,min_eq_left (by omega)]
  rw [basisUnit,rationalFunction_pattern_at _ _ _ _ _ hi.1,if_neg (Nat.not_dvd_of_pos_of_lt hi.1 lt),r]
  by_cases h : i=a
  · subst a
    simp [singlePower]
  · simp [singlePower,h,show i.val ≠ a.val from fun e ↦ h (Subtype.ext e)]

/-- If an integer combination of the divisors of these units vanishes, every
coefficient is zero. A prime larger than the coefficient detects it by its Euler pattern. -/
theorem yang_divisors_independent (odd : Odd N) (m : ↥(indices N) → ℤ)
    (zero : ∀ v : GeometricPlace N, (∑ a : ↥(indices N),
      m a * v.ord (ι (basisUnit odd a).val)) = 0) : m = 0 := by
  classical
  let S : Additive Fˣ := ∑ a : ↥(indices N), m a • ofMul (basisUnit odd a)
  have ord (v : GeometricPlace N) : v.ord (ι S.toMul.val) = v.ord (ι (1 : Fˣ).val) := by
    change geometricOrderHom v S = v.ord (ι 1)
    rw [map_one,v.ord_one]
    change geometricOrderHom v (∑ a : ↥(indices N), m a • ofMul (basisUnit odd a)) = 0
    rw [map_sum]
    simp only [map_zsmul,zsmul_eq_mul,Int.cast_id]
    exact zero v
  obtain ⟨c,hc⟩ := equal_orders_rational_ratio N S.toMul 1 ord
  rw [mul_one] at hc
  have eval (i : ↥(indices N)) (ℓ : ℕ) [Fact ℓ.Prime] : ((m i * (12*(N:ℤ)):ℤ):ZMod ℓ) = 0 := by
    have eqn : Fourier.pattern N ℓ S = 0 := by
      change Fourier.pattern N ℓ (ofMul S.toMul) = 0
      rw [hc,rational_scalar_pattern]
    have v := congrFun eqn i.val
    change (Fourier.pattern N ℓ (∑ a : ↥(indices N), m a • ofMul (basisUnit odd a))) i.val = 0 at v
    rw [map_sum,Finset.sum_apply] at v
    simp only [map_zsmul,Pi.smul_apply,zsmul_eq_mul,basisUnit_pattern] at v
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun a _ ne ↦ by rw [if_neg ne.symm,mul_zero]),
      if_pos rfl] at v
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using v
  funext i
  let t := m i * (12*(N:ℤ))
  obtain ⟨ℓ,large,prime⟩ := Nat.exists_infinite_primes (t.natAbs+1)
  let : Fact ℓ.Prime := ⟨prime⟩
  have divides : (ℓ:ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (eval i ℓ)
  have van : t = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides (by rw [Int.natAbs_natCast]; omega)
  exact (mul_eq_zero.mp van).resolve_right (mul_ne_zero (by decide) (by exact_mod_cast NeZero.ne N))

end OggCES.J1.Yang

