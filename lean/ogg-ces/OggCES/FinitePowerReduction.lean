module

public import OggCES.AffineTorsionFiber

/-! Specialization of torsion on a group scheme whose multiplication morphism is affine. -/

@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.AffineGroupReduction

open CategoryTheory AlgebraicGeometry Scheme MonObj GrpObj Limits
open scoped MonObj

universe u
variable {S : Scheme.{u}} {G : Grp (Over S)} [IsCommMonObj G.X]

/-- To test torsion under specialization it suffices to test the actual n-division subgroup. -/
theorem via_torsion_fiber {T U : Over S} (s : U ⟶ T) (n : ℕ)
    (test : ∀ y : T ⟶ (identityFiber (powerMap G n)).X, y ^ n = 1 → s ≫ y = 1 → y = 1)
    (x : T ⟶ G.X) (hx : x ^ n = 1) (hs : s ≫ x = 1) : x = 1 := by
  let f := powerMap G n
  have eqn : x ≫ f.hom.hom = 1 := by rw [powerMap_section,hx]
  obtain ⟨y,hy⟩ := exists_fiber_lift x eqn
  let j := (fiberInclusion f).hom.hom
  have hp : y^n = 1 := by
    apply (cancel_mono j).mp
    rw [MonObj.pow_comp,MonObj.one_comp]
    change (y ≫ (fiberInclusion f).hom.hom)^n = 1
    rw [hy,hx]
  have hr : s ≫ y = 1 := by
    apply (cancel_mono j).mp
    rw [Category.assoc,MonObj.one_comp]
    change s ≫ (y ≫ (fiberInclusion f).hom.hom) = 1
    rw [hy,hs]
  rw [← hy,test y hp hr,MonObj.one_comp]

variable {R D : Type u} [CommRing R] [CommRing D] [Algebra R D]
variable [IsNoetherianRing R] [IsLocalRing R] [Nontrivial D]
variable (G : Grp (Over (Spec ↧R))) [IsCommMonObj G.X]

theorem local_injOn_of_affine_power (n : ℕ) [IsAffineHom (powerMap G n).hom.hom.left]
    (hu : IsUnit (n : R)) :
    Set.InjOn (fun x : (Spec ↧R).asOver (Spec ↧R) ⟶ G.X ↦ baseChangeArrow (D := D) ≫ x)
      {x | x^n = 1} := by
  intro x hx y hy he
  change x ^ n = 1 at hx
  change y ^ n = 1 at hy
  change baseChangeArrow (D := D) ≫ x = baseChangeArrow ≫ y at he
  apply div_eq_one.mp
  apply via_torsion_fiber (baseChangeArrow (D := D)) n
    (scheme_kernel (identityFiber (powerMap G n)) n hu)
  · simp [div_pow,hx,hy]
  · rw [GrpObj.comp_div,he,div_self']

section Padic

variable (p : ℕ) [Fact p.Prime]
local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
variable (H : Grp (Over (Spec ↧ℤ_[p]))) [IsCommMonObj H.X]

/-- At every odd unramified prime, an affine multiplication-by-n morphism suffices
to detect n-torsion even when p divides n. The ambient group scheme can be proper. -/
theorem padic_odd_injOn_of_affine_power (hp : 2 < p) (n : ℕ) (hn : 0 < n)
    [IsAffineHom (powerMap H n).hom.hom.left] :
    Set.InjOn (fun x : (Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ H.X ↦
      baseChangeArrow (D := ZMod p) ≫ x) {x | x^n = 1} := by
  intro x hx y hy he
  change x ^ n = 1 at hx
  change y ^ n = 1 at hy
  change baseChangeArrow (D := ZMod p) ≫ x = baseChangeArrow ≫ y at he
  apply div_eq_one.mp
  apply via_torsion_fiber (baseChangeArrow (D := ZMod p)) n
  · intro a ha hr
    exact padic_odd_scheme_kernel p (identityFiber (powerMap H n)) hp a
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,ha⟩) hr
  · simp [div_pow,hx,hy]
  · rw [GrpObj.comp_div,he,div_self']

/-- Finite multiplication-by-n gives the same result for nonaffine ambient group schemes. -/
theorem padic_odd_injOn_of_finite_power (hp : 2 < p) (n : ℕ) (hn : 0 < n)
    [IsFinite (powerMap H n).hom.hom.left] :
    Set.InjOn (fun x : (Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ H.X ↦
      baseChangeArrow (D := ZMod p) ≫ x) {x | x^n = 1} :=
  padic_odd_injOn_of_affine_power p H hp n hn

end Padic

end OggCES.AffineGroupReduction
