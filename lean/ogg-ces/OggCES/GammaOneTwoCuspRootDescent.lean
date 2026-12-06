import OggCES.GammaOneCongruenceParabolics
import OggCES.GammaOneTowerRootAtInfinity
import OggCES.GammaOneCuspFourierPeriod
import OggCES.CDTIharaReduction

/-! # Descent of congruence radicals from two geometric cusp orders on X₁(N) -/

noncomputable section
namespace OggCES.J1.Fourier

open AlgebraicCurve ModularCurve ModularGroup CongruenceSubgroup
open OggCES.J0 CongruenceFourier CubicCharacter OggCES.J1.Cuspidal OggCES.J1.GoodHecke
open scoped MatrixGroups

/-- Within the congruence tower, the two parabolic generators suffice for Γ₁(N)-invariance. -/
theorem fixed_of_cusp_parabolics (N : ℕ) (y : tower)
    (upper : modularSlash T y = y) (lower : modularSlash (lowerGenerator N).val y = y) :
    y ∈ slashFixed (Gamma1 N) := by
  let H := FiniteOrbit.stabilizer modularGroupAction y
  have inv_iff (g : SL(2,ℤ)) : g⁻¹ ∈ H ↔ modularSlash g y = y := by
    change modularSlash g⁻¹⁻¹ y = y ↔ _
    rw [inv_inv]
  have mem {g : SL(2,ℤ)} (e : modularSlash g y = y) : g ∈ H := by
    simpa only [inv_inv] using H.inv_mem ((inv_iff g).mpr e)
  obtain ⟨m,period⟩ := exists_principal_fixed y
  have all := gammaOne_le_of_congruence_parabolics (N := N) m.property H
    (fun g hg => mem (period g hg)) (mem upper) (mem lower)
  exact fun g hg => (inv_iff g).mp (all ((Gamma1 N).inv_mem hg))

variable (N : ℕ) [NeZero N]
local notation "F" => x1FunctionField N
local notation "ι" => rationalFunctionHom F

/-- A tower radical is fixed by a given cusp parabolic if its power descends
to X₁(N) and the normalized geometric order there is divisible by its exponent. -/
theorem radical_fixed_at_geometric_cusp {n : ℕ} (hn : 0 < n) (f : Fˣ) (y : tower)
    (power : (towerEmbedding N f.val).val = y^n) (g : SL(2,ℤ)) (a : ℤ)
    (period : g*T^a*g⁻¹ ∈ Gamma1 N)
    (div : (n : ℤ) ∣ (fourierCuspPlace N g).ord (ι f.val)) :
    modularSlash (g*T^a*g⁻¹) y = y := by
  let v := fourierCuspPlace N g
  let z := modularSlash g y
  have nf : (towerEmbedding N f.val).val ≠ 0 := fun h => (map_ne_zero _).mpr f.ne_zero (Subtype.ext h)
  have ny : y ≠ 0 := fun h => nf (power.trans (by rw [h,zero_pow hn.ne']))
  have chartPower : modularSlash g (towerEmbedding N f.val).val = z^n := by rw [power,map_pow]
  have fixed : modularSlash (T^a) (z^n) = z^n := by
    rw [← chartPower, ← modularSlash_mul, show g*T^a = (g*T^a*g⁻¹)*g by simp,
      modularSlash_mul, (towerEmbedding N f.val).property _ period]
  obtain ⟨k,hk⟩ := cusp_pole_dvd_period N g a ((show Gamma1 N ≤ projectiveGammaOne N from le_sup_left) period)
  obtain ⟨b,hb⟩ := div
  have geo := fourierCuspPlace_order N g (ι f.val) ((map_ne_zero _).mpr f.ne_zero)
  change ((v.ord (ι f.val) : ℤ) : ℚ) = -((v.ord (geometricJ N) : ℤ) : ℚ) *
    (modularSlash g (geometricEmbedding N (ι f.val)).val).val.order at geo
  rw [geometricEmbedding_rational,chartPower] at geo
  change ((v.ord (ι f.val) : ℤ) : ℚ) = -((v.ord (geometricJ N) : ℤ) : ℚ) * (z.val^n).order at geo
  rw [show v.ord (ι f.val) = _ from hb,Int.cast_mul,Int.cast_natCast,HahnSeries.order_pow,nsmul_eq_mul] at geo
  have order : (b : ℚ) = -((v.ord (geometricJ N) : ℤ) : ℚ)*z.val.order := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℚ) ≠ 0)
    linear_combination geo
  have translated : modularSlash (T^a) z = z := by
    apply translate_fixed_of_width_order hn ((map_ne_zero _).mpr ny) a fixed
    refine ⟨k*b, ?_⟩
    rw [show a = -(v.ord (geometricJ N))*k from hk,Int.cast_mul,Int.cast_neg,Int.cast_mul,order]
    ring
  rw [modularSlash_mul,modularSlash_mul,show modularSlash (T^a) (modularSlash g y) = _ from translated,
    ← modularSlash_mul,mul_inv_cancel,modularSlash_one]

private theorem lower_at_zero (N : ℕ) : S*T^(-(N : ℤ))*S⁻¹ = (lowerGenerator N).val := by
  apply Subtype.ext
  rw [OggCES.CDT.Ihara.conjugate_T_entries]
  change !![1,0;-(-(N : ℤ)),1] = !![1,0;(N:ℤ)*1,1]
  simp

/-- On every positive level, a tower n-th root descends, up to a rational
constant, if the orders at infinity and zero of its power are divisible by n. -/
theorem rational_factor_of_two_cusp_orders {n : ℕ} (hn : 0 < n) (f : Fˣ)
    (root : ∃ y : tower, y^n = (towerEmbedding N f.val).val)
    (infty : (n : ℤ) ∣ (infinityPlace N).ord (ι f.val))
    (zero : (n : ℤ) ∣ (fourierCuspPlace N S).ord (ι f.val)) :
    ∃ h : Fˣ, ∃ c : ℚ, c ≠ 0 ∧ f.val = (c : F)*h.val^n := by
  obtain ⟨y,pow⟩ := root
  have nf : (towerEmbedding N f.val).val ≠ 0 := fun h => (map_ne_zero _).mpr f.ne_zero (Subtype.ext h)
  have ny : y ≠ 0 := fun h => nf (pow.symm.trans (by rw [h,zero_pow hn.ne']))
  have upper : T ∈ Gamma1 N := by rw [Gamma1_mem]; simp [T]
  have lower : (lowerGenerator N).val ∈ Gamma1 N := by
    apply (Gamma1_mem ..).mpr
    change ((1 : ℤ) : ZMod N) = 1 ∧ ((1 : ℤ) : ZMod N) = 1 ∧ (((N : ℤ)*1 : ℤ) : ZMod N) = 0
    simp
  have U := radical_fixed_at_geometric_cusp N hn f y pow.symm 1 1
    (by simpa only [one_mul,inv_one,mul_one,zpow_one] using upper) ((fourierCuspPlace_one N).symm ▸ infty)
  have L := radical_fixed_at_geometric_cusp N hn f y pow.symm S (-(N : ℤ)) ((lower_at_zero N).symm ▸ lower) zero
  have fixed := fixed_of_cusp_parabolics N y (by simpa only [one_mul,inv_one,mul_one,zpow_one] using U)
    (by rwa [lower_at_zero] at L)
  obtain ⟨h,c,hc,eqn⟩ := rational_radical_up_to_scalar hn y ny fixed f.val pow.symm
  have nh : h ≠ 0 := fun z => f.ne_zero (eqn.trans (by rw [z,zero_pow hn.ne',mul_zero]))
  exact ⟨Units.mk0 h nh,c,hc,eqn⟩

end OggCES.J1.Fourier

