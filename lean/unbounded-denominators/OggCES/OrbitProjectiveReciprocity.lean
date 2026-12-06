module

public import OggCES.OrbitDeterminant

/-! Determinant reciprocity on the projective labels of the j-branches.
A bottom row is read modulo N up to multiplication by a unit. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open OrbitReciprocity
open scoped MatrixGroups
local instance (n : ℕ+) : NeZero (n:ℕ) := ⟨n.property.ne'⟩

abbrev branchCoset (N : ℕ) (g : SL(2,ℤ)) : GammaZeroCosets N := QuotientGroup.mk g⁻¹

private theorem expand_split {N : ℕ} (hn : 0 < N) {g : SL(2,ℤ)} (s : CuspSplit N g) :
    expansion hn (branchCoset N g) = branch (s.a^2) (pow_ne_zero _ s.apos.ne') (RationalTranslation.phase s.k ^ s.t) := by
  apply eq_of_evaluates hn (evaluates_expansion hn _)
  intro z
  simpa only [branchCoset,analyticJBranch_mk,inv_inv] using evaluates_split hn s z

/-- The projective label of a coefficient conjugate is obtained by multiplying
the second coordinate by the cyclotomic determinant modulo N. -/
theorem permutation_bottom_row (N : ℕ+) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (g : SL(2,ℤ)) :
    ∃ (h : SL(2,ℤ)) (c : ZMod N),
      permutation N.property (complexLift σ) (branchCoset N g) = branchCoset N h ∧
      (h 1 0 : ZMod N) = c*(g 1 0) ∧
      (h 1 1 : ZMod N) = c*((levelDeterminant N σ).val*(g 1 1)) := by
  let s := (split_nonempty N N.property g).some
  let k : ℕ+ := ⟨s.k,s.kpos⟩
  let _ : NeZero s.k := ⟨s.kpos.ne'⟩
  let ζ := RationalTranslation.phase_primitive s.kpos
  let v := ζ.autToPow ℚ (complexLift σ)
  obtain ⟨h,r,m,ha,hk,ht,hm⟩ := reindex_split N.property s v
  have perm : permutation N.property (complexLift σ) (branchCoset N g) = branchCoset N h := by
    apply expansion_injective N.property
    apply (expansion_permutation N.property (complexLift σ) (branchCoset N g)).trans
    apply (congrArg (FourierGalois.act ℂ (complexLift σ).toRingEquiv) (expand_split N.property s)).trans
    apply (Eq.trans · (expand_split N.property r).symm)
    rw [cyclotomic_branch s (complexLift σ), ht, hk]
    have ep : RationalTranslation.phase s.k ^ m = RationalTranslation.phase s.k ^ v.val.val := by
      apply pow_eq_pow_of_modEq _ ζ.pow_eq_one
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      rwa [ZMod.natCast_zmod_val]
    simp only [zpow_mul,zpow_natCast,ep,v,ha]
  let d := (levelDeterminant N σ).val.val
  have dv : (s.k:ℕ) ∣ (N:ℕ) := ⟨s.a, by exact s.ak.symm.trans (Nat.mul_comm ..)⟩
  have residue : (d : ZMod s.k) = v.val := by
    have eqn := congrArg Units.val (levelDeterminant_compatible (m := N) (n := k) dv σ)
    rw [levelDeterminant_complex k σ] at eqn
    change (ZMod.castHom dv (ZMod s.k)) (levelDeterminant N σ).val = v.val at eqn
    rw [← eqn]
    calc
      _ = ZMod.castHom dv (ZMod s.k) (d : ZMod N) := (map_natCast ..).symm
      _ = _ := by rw [show (d : ZMod N) = _ from ZMod.natCast_zmod_val _]
  obtain ⟨q,hq⟩ : (s.k:ℤ) ∣ (m:ℤ)-d := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp
    simpa only [Int.cast_natCast] using residue.trans hm.symm
  have crossZ : (N:ℤ) ∣ g 1 0*h 1 1 - (d:ℤ)*g 1 1*h 1 0 := by
    refine ⟨s.h 1 0*r.h 1 0*q*s.t+s.h 1 0*r.h 1 1-(d:ℤ)*s.h 1 1*r.h 1 0, ?_⟩
    rw [s.y0,s.y1,r.y0,r.y1,ha,hk,ht]
    have ak : (N:ℤ) = (s.a:ℤ)*s.k := by exact_mod_cast s.ak.symm
    rw [ak]
    linear_combination (s.a:ℤ)*s.h 1 0*r.h 1 0*s.t*hq
  have cross : (g 1 0 : ZMod N)*(h 1 1) = ((levelDeterminant N σ).val*(g 1 1))*(h 1 0) := by
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr crossZ
    push_cast at zero
    simpa only [d,ZMod.natCast_zmod_val,sub_eq_zero] using zero
  obtain ⟨x,y,xy⟩ := g.isCoprime_row 1
  let D := levelDeterminant N σ
  let a : ZMod N := x
  let b : ZMod N := (y:ZMod N)*D⁻¹.val
  have bez : a*(g 1 0) + b*(D.val*(g 1 1)) = 1 := by
    have z := congrArg (Int.castRingHom (ZMod N)) xy
    simpa [a,b,mul_assoc] using z
  refine ⟨h, a*(h 1 0) + b*(h 1 1), perm, ?_, ?_⟩
  · linear_combination -(h 1 0 : ZMod N)*bez - b*cross
  · linear_combination -(h 1 1 : ZMod N)*bez + a*cross

/-- Entries of the modular relation γ·diag(1,d) = diag(1,d)·δ modulo N. -/
def determinantConjugate {N : ℕ} (d : (ZMod N)ˣ) (γ δ : SL(2,ℤ)) : Prop :=
  (γ 0 0 : ZMod N) = δ 0 0 ∧ d.val*(γ 0 1) = (δ 0 1 : ZMod N) ∧
  (γ 1 0 : ZMod N) = d.val*(δ 1 0) ∧ (γ 1 1 : ZMod N) = δ 1 1

private theorem coset_of_cross {N : ℕ} (g h : SL(2,ℤ))
    (eqn : (g 1 0 : ZMod N)*(h 1 1) - (g 1 1 : ZMod N)*(h 1 0) = 0) :
    branchCoset N g = branchCoset N h := by
  apply QuotientGroup.eq.mpr
  rw [inv_inv, CongruenceSubgroup.Gamma0_mem]
  change (((g.val * h⁻¹.val) 1 0 : ℤ) : ZMod N) = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.SL2_inv_expl]
  simpa [sub_eq_add_neg] using eqn

private theorem bottom_mul (N : ℕ) (g γ : SL(2,ℤ)) (i : Fin 2) :
    ((g*γ) 1 i : ZMod N) = (g 1 0 : ZMod N)*(γ 0 i) + (g 1 1 : ZMod N)*(γ 1 i) := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem coset_translate (N : ℕ) (g γ : SL(2,ℤ)) :
    γ⁻¹ • branchCoset N g = branchCoset N (g*γ) := by simp [branchCoset, mul_inv_rev]

/-- On every j-orbit the action of the absolute Galois group intertwines
all special-linear matrices with their determinant conjugates. -/
theorem permutation_slash_determinant (N : ℕ+) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    (γ δ : SL(2,ℤ)) (diag : determinantConjugate (levelDeterminant N σ) γ δ)
    (c : GammaZeroCosets N) :
    permutation N.property (complexLift σ) (γ⁻¹ • c) =
      δ⁻¹ • permutation N.property (complexLift σ) c := by
  suffices ∀ g : SL(2,ℤ), permutation N.property (complexLift σ) (γ⁻¹ • branchCoset N g) =
      δ⁻¹ • permutation N.property (complexLift σ) (branchCoset N g) by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    simpa [branchCoset] using this a⁻¹
  intro g
  obtain ⟨h,a,eh,h₀,h₁⟩ := permutation_bottom_row N σ g
  obtain ⟨k,b,ek,k₀,k₁⟩ := permutation_bottom_row N σ (g*γ)
  rw [coset_translate N g γ, ek, eh]
  apply (Eq.trans · (coset_translate N h δ).symm)
  apply coset_of_cross
  obtain ⟨e₀,e₁,e₂,e₃⟩ := diag
  simp only [bottom_mul] at k₀ k₁ ⊢
  rw [k₀,k₁,h₀,h₁,e₀,e₂,e₃]
  linear_combination -a*b*(g 1 0 : ZMod N)*((g 1 0 : ZMod N)*(δ 0 0) +
    (levelDeterminant N σ).val*(g 1 1)*(δ 1 0))*e₁

end OggCES.J0.CongruenceFourier

