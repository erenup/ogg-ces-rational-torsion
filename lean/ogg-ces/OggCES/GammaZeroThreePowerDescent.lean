import OggCES.IntegralEulerExponent
import OggCES.GammaZeroCubicGeometricDescent

/-! # Higher cubic Kummer descent on the compact curve X₀(N) -/

noncomputable section
namespace OggCES.J0.RationalFourier
open AlgebraicCurve ModularCurve IntegralFourier

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N

/-- If div(u)=3^a D, the full set of 3-adic Euler exponents of u being
divisible by 3^a makes D the divisor of a rational function on X₀(N). -/
theorem principal_of_three_power_exponents (a : ℕ) (D : Divisor C E) (u : (jField N)ˣ)
    (orders : ∀ v, v.ord (geometric N u.val)=(3:ℤ)^a*D v)
    (coordinates : ∀ i, (3:ℤ_[3])^a ∣ integralExponent 3 N i (.ofMul u)) :
    ∃ h : jField N, h ≠ 0 ∧ ∀ v, D v = v.ord (geometric N h) := by
  induction a generalizing u with
  | zero => exact ⟨u.val,u.ne_zero,fun v => by simpa only [pow_zero,one_mul] using (orders v).symm⟩
  | succ a ih =>
    have threeOrders (v : Place C E) : (3:ℤ) ∣ v.ord (geometric N u.val) := by
      rw [orders,pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have pat : fourierPattern 3 N (.ofMul u) = 0 := by
      funext n
      cases n with
      | zero => rfl
      | succ i =>
        change PadicInt.toZMod (integralExponent 3 N i (.ofMul u)) = 0
        rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
        exact (dvd_pow_self (3:ℤ_[3]) (Nat.succ_ne_zero a)).trans (coordinates i)
    obtain ⟨c,h,nc,nh,factor⟩ := rational_cube_of_geometric_orders N u threeOrders pat
    let b := Units.mk0 h nh
    let scalar := Units.map (algebraMap ℚ (jField N)).toMonoidHom (Units.mk0 c nc)
    have fac : Additive.ofMul u = Additive.ofMul scalar + (3:ℕ) • Additive.ofMul b := by
      apply Additive.toMul.injective
      apply Units.ext
      simp only [toMul_add,toMul_nsmul,toMul_ofMul,Units.val_mul,Units.val_pow_eq_pow_val]
      change u.val = algebraMap ℚ (jField N) c * h^3
      rw [eq_ratCast]
      exact factor
    apply ih b
    · intro v
      have eqn := orders v
      have con : geometric N (c:jField N) = algebraMap C E (c:C) := by rw [map_ratCast,map_ratCast]
      have nz : (c:C) ≠ 0 := by exact_mod_cast nc
      have hb := (map_ne_zero (geometric N)).mpr nh
      rw [factor,map_mul,map_pow,con,v.ord_mul ((map_ne_zero _).mpr nz) (pow_ne_zero _ hb),
        ConstantReduction.ord_algebraMap v nz,zero_add,← zpow_natCast,v.ord_zpow,pow_succ'] at eqn
      change v.ord (geometric N h) = _
      rw [mul_assoc] at eqn
      exact mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) eqn
    · intro i
      obtain ⟨q,hq⟩ := coordinates i
      rw [fac,map_add,map_nsmul,show integralExponent 3 N i (.ofMul scalar)=0
        from integralExponent_scalar 3 N i _,zero_add,nsmul_eq_mul,pow_succ',mul_assoc] at hq
      exact ⟨q,mul_left_cancel₀ (by norm_num : (3:ℤ_[3]) ≠ 0) hq⟩

end OggCES.J0.RationalFourier

