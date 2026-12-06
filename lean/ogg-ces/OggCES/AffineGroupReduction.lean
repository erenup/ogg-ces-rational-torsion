module

public import OggCES.ConvolutionCongruence
public import Mathlib.NumberTheory.Padics.RingHoms

/-! Specialization of torsion points on an affine group scheme over a local ring. -/

@[expose] public section
noncomputable section

namespace OggCES.AffineGroupReduction

open WithConv Coalgebra
open OggCES.ConvolutionCongruence

variable {R B D : Type*} [CommRing R] {A : Type*} [CommRing A]
  [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]

/-- Point specialization on a bialgebra, given by postcomposition of points. -/
def specialize [Bialgebra R A] (f : B →ₐ[R] D) :
    WithConv (A →ₐ[R] B) →* WithConv (A →ₐ[R] D) where
  toFun x := toConv (f.comp x.ofConv)
  map_one' := WithConv.ext (AlgHom.ext fun a ↦ f.commutes (counit a))
  map_mul' x y := WithConv.ext (AlgHom.comp_convMul_distrib f x y)

@[simp] theorem specialize_apply [Bialgebra R A] (f : B →ₐ[R] D)
    (x : WithConv (A →ₐ[R] B)) (a : A) : specialize f x a = f (x a) := rfl

/-- The identity fiber for a separated adic topology has trivial n-torsion when n is a unit. -/
theorem eq_one_of_specialize_eq_one [Bialgebra R A] (f : B →ₐ[R] D)
    (hsep : (⨅ k : ℕ, (RingHom.ker f.toRingHom) ^ k) = ⊥)
    {n : ℕ} (hu : IsUnit (n : B)) {x : WithConv (A →ₐ[R] B)}
    (hx : x ^ n = 1) (hs : specialize f x = 1) : x = 1 := by
  let t := toConv x.ofConv.toLinearMap
  have hp : t ^ n = 1 := by
    rw [← AlgHom.toLinearMap_convPow,hx,AlgHom.toLinearMap_convOne]
  have hI : InIdeal (RingHom.ker f.toRingHom) (t - 1) := by
    intro a
    have ha := congrArg (fun y : WithConv (A →ₐ[R] D) ↦ y a) hs
    change f (x a) = algebraMap R D (counit a) at ha
    change f (x a - algebraMap R B (counit a)) = 0
    rw [map_sub,f.commutes,ha,sub_self]
  have ht := eq_one_of_torsion hsep hI hp hu
  apply WithConv.ext
  apply AlgHom.toLinearMap_injective
  exact WithConv.toConv_injective ht

section Local

variable [IsLocalRing R] [IsNoetherianRing R] [Nontrivial D] [HopfAlgebra R A]

/-- The kernel theorem for the actual point map of an affine group over a Noetherian local ring. -/
theorem local_kernel (n : ℕ) (hu : IsUnit (n : R)) (x : WithConv (A →ₐ[R] R))
    (hx : x ^ n = 1) (hs : specialize (Algebra.ofId R D) x = 1) : x = 1 := by
  apply eq_one_of_specialize_eq_one (Algebra.ofId R D) _ hu hx hs
  apply Ideal.iInf_pow_eq_bot_of_isLocalRing
  exact RingHom.ker_ne_top _

variable [IsCocomm R A]

/-- Reduction is injective on the n-torsion points of a commutative affine group. -/
theorem local_injOn (n : ℕ) (hu : IsUnit (n : R)) :
    Set.InjOn (specialize (A := A) (Algebra.ofId R D))
      {x : WithConv (A →ₐ[R] R) | x ^ n = 1} := by
  intro x hx y hy he
  change x ^ n = 1 at hx
  change y ^ n = 1 at hy
  apply div_eq_one.mp
  apply local_kernel (D := D) n hu
  · simp [div_pow,hx,hy]
  · rw [div_eq_mul_inv,map_mul,he,← map_mul,mul_inv_cancel,map_one]

end Local

section Padic

variable (p : ℕ) [Fact p.Prime]
local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra

variable (A : Type*) [CommRing A] [HopfAlgebra ℤ_[p] A]

/-- From integral points to points over the residue field, on coordinates by reduction mod p. -/
def padicReduction : WithConv (A →ₐ[ℤ_[p]] ℤ_[p]) →* WithConv (A →ₐ[ℤ_[p]] ZMod p) :=
  specialize (Algebra.ofId _ _)

@[simp] theorem padicReduction_apply (x : WithConv (A →ₐ[ℤ_[p]] ℤ_[p])) (a : A) :
    padicReduction p A x a = PadicInt.toZMod (x a) := rfl

theorem unit_of_not_dvd (n : ℕ) (hn : ¬ p ∣ n) : IsUnit (n : ℤ_[p]) := by
  by_contra h
  have hm : (n:ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := h
  rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast] at hm
  exact hn ((ZMod.natCast_eq_zero_iff n p).mp hm)

theorem padic_kernel (n : ℕ) (hn : ¬ p ∣ n)
    (x : WithConv (A →ₐ[ℤ_[p]] ℤ_[p])) (hx : x ^ n = 1)
    (hs : padicReduction p A x = 1) : x = 1 :=
  local_kernel n (unit_of_not_dvd p n hn) x hx hs

theorem padic_injOn [IsCocomm ℤ_[p] A] (n : ℕ) (hn : ¬ p ∣ n) :
    Set.InjOn (padicReduction p A) {x : WithConv (A →ₐ[ℤ_[p]] ℤ_[p]) | x ^ n = 1} :=
  local_injOn n (unit_of_not_dvd p n hn)

end Padic

end OggCES.AffineGroupReduction
