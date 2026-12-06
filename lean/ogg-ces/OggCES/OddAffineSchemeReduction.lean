module

public import OggCES.AffineSchemeReduction
public import OggCES.OddConvolutionTorsion
public import Mathlib.Data.Nat.Factorization.Induction

/-! At an unramified odd prime, reduction detects every torsion point of an affine group scheme. -/

@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.AffineGroupReduction

open WithConv Coalgebra ConvolutionCongruence
open CategoryTheory AlgebraicGeometry Scheme MonObj GrpObj
open scoped MonObj

variable (p : ℕ) [Fact p.Prime]
local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra

variable (A : Type*) [CommRing A] [HopfAlgebra ℤ_[p] A]

/-- The unramified odd-prime calculation, including torsion of order p itself. -/
theorem padic_characteristic_kernel (hp : 2 < p) (x : WithConv (A →ₐ[ℤ_[p]] ℤ_[p]))
    (hx : x ^ p = 1) (hs : padicReduction p A x = 1) : x = 1 := by
  let t := toConv x.ofConv.toLinearMap
  have hpw : t ^ p = 1 := by
    rw [← AlgHom.toLinearMap_convPow,hx,AlgHom.toLinearMap_convOne]
  have hI : InIdeal (Ideal.span {(p : ℤ_[p])}) (t - 1) := by
    intro a
    rw [← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,RingHom.mem_ker]
    change PadicInt.toZMod (x a - counit a) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun y : WithConv (A →ₐ[ℤ_[p]] ZMod p) ↦ y a) hs
  have hsep := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal ℤ_[p])
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
  rw [PadicInt.maximalIdeal_eq_span_p] at hsep
  have ht := eq_one_of_prime_torsion p hp (NeZero.ne (p : ℤ_[p])) hsep hI hpw
  apply WithConv.ext
  apply AlgHom.toLinearMap_injective
  exact WithConv.toConv_injective ht

/-- All positive torsion orders are detected by reduction at an odd unramified prime. -/
theorem padic_odd_kernel (hp : 2 < p) (n : ℕ) :
    0 < n → ∀ x : WithConv (A →ₐ[ℤ_[p]] ℤ_[p]), x ^ n = 1 →
      padicReduction p A x = 1 → x = 1 := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    intro _ x hx hs
    by_cases h : p = q
    · subst q; exact padic_characteristic_kernel p A hp x hx hs
    · exact padic_kernel p A q (fun dv ↦ h ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp dv))
        x hx hs
  | mul a b ia ib =>
    intro h x hx hs
    have pos : 0 < a ∧ 0 < b := by
      constructor <;> by_contra! hc <;> simp [Nat.eq_zero_of_le_zero hc] at h
    apply ia pos.1 x _ hs
    apply ib pos.2 (x ^ a)
    · rwa [← pow_mul]
    · rw [map_pow,hs,one_pow]

variable (G : Grp (Over (Spec ↧ℤ_[p]))) [IsAffine G.X.left]

/-- A torsion section of an affine group scheme over the unramified odd p-adic integers
which reduces to the identity is itself the identity. -/
theorem padic_odd_scheme_kernel (hp : 2 < p)
    (x : (Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X) (hx : IsOfFinOrder x)
    (hs : baseChangeArrow (D := ZMod p) ≫ x = 1) : x = 1 := by
  obtain ⟨n,hn,hx⟩ := hx.exists_pow_eq_one
  exact scheme_kernel_of_coordinates G n (fun A _ _ ↦ padic_odd_kernel p A hp n hn) x hx hs

set_option maxHeartbeats 800000 in
/-- Full torsion subgroup injectivity for commutative affine group schemes, including p-primary torsion. -/
theorem padic_odd_scheme_torsion_injOn [IsCommMonObj G.X] (hp : 2 < p) :
    Set.InjOn (fun x : (Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X ↦
      baseChangeArrow (D := ZMod p) ≫ x) {x | IsOfFinOrder x} := by
  intro x hx y hy he
  change IsOfFinOrder x at hx
  change IsOfFinOrder y at hy
  obtain ⟨a,ha,hx⟩ := IsOfFinOrder.exists_pow_eq_one hx
  obtain ⟨b,hb,hy⟩ := IsOfFinOrder.exists_pow_eq_one hy
  apply div_eq_one.mp
  apply padic_odd_scheme_kernel p G hp
  · apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨a*b,Nat.mul_pos ha hb,?_⟩
    rw [div_pow,pow_mul,hx,Nat.mul_comm a b,pow_mul,hy,one_pow,one_pow,div_self']
  · change baseChangeArrow (D := ZMod p) ≫ x = baseChangeArrow ≫ y at he
    rw [GrpObj.comp_div,he,div_self']

end OggCES.AffineGroupReduction
