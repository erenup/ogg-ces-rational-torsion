import OggCES.CDTPrincipalActionKernel
import OggCES.PrincipalLayerRigidity
import OggCES.PrimePowerTowerGalois

/-! # The exact kernel on each arithmetic principal modular function field

A trivial action on level n fixes the invariant field of Γ(n) inside level
2n. Artin's fixed-field theorem then supplies an element of Γ(n) inducing
the same automorphism upstairs. The sign test at level 2n detects their
quotient modulo n, including the full two-primary part of the level. -/

noncomputable section
namespace OggCES.J0.CongruenceFourier
open CongruenceSubgroup Matrix
open scoped MatrixGroups

theorem principalAction_eq_one_iff (n : ℕ+) (g : SL(2,ℤ)) :
    principalAction n g=1 ↔ reduceSL n g=1 ∨ reduceSL n g= -1 := by
  constructor
  · intro fix
    let m : ℕ+ := ⟨2*(n:ℕ),Nat.mul_pos (by decide) n.property⟩
    let K := (Gamma n).map (principalAction m)
    let E := FixedPoints.subfield K (principalFixed m)
    let _ : Finite K := Finite.of_injective
      (fun k : K ↦ (⟨k.val,by obtain ⟨h,_,eh⟩ := k.property; exact ⟨h,eh⟩⟩ : (principalAction m).range))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z : (principalAction m).range ↦ z.val) h))
    have fixed (x : E) : principalAction m g x.val=x.val := by
      have hx : x.val.val∈principalFixed n := by
        intro h hh
        have eqn := x.property (⟨principalAction m h⁻¹,h⁻¹,(Gamma n).inv_mem hh,rfl⟩ : K)
        have e : modularSlash (h⁻¹)⁻¹ x.val.val=x.val.val := congrArg Subtype.val eqn
        simpa only [inv_inv] using e
      exact Subtype.ext (congrArg (fun y : principalFixed n ↦ y.val) (RingEquiv.congr_fun fix ⟨x.val.val,hx⟩))
    let φ : principalFixed m ≃ₐ[E] principalFixed m :=
      AlgEquiv.ofRingEquiv (f:=principalAction m g) fixed
    obtain ⟨k,ek⟩ := FixedPoints.toAlgAut_surjective K (principalFixed m) φ
    obtain ⟨h,hh,eh⟩ := k.property
    have same : principalAction m h=principalAction m g := eh.trans (congrArg AlgEquiv.toRingEquiv ek)
    have one : principalAction m (g*h⁻¹)=1 := by rw [map_mul,map_inv,same,mul_inv_cancel]
    have sg := sign_of_trivial_principal_action n.property (g:=g*h⁻¹) (fun x hx ↦
      congrArg Subtype.val (RingEquiv.congr_fun one ⟨x,hx⟩))
    have red : reduceSL n h=1 := hh
    change reduceSL (n:ℕ) (g*h⁻¹)=1 ∨ reduceSL (n:ℕ) (g*h⁻¹)= -1 at sg
    simpa only [map_mul,map_inv,red,inv_one,mul_one] using sg
  · rintro (one|neg)
    · rw [← map_one (principalAction n)]
      exact principalAction_eq_of_reduce (by rwa [map_one])
    · have eqn : principalAction n g=principalAction n (-1) := principalAction_eq_of_reduce (by
        rw [neg]; ext i j; fin_cases i <;> fin_cases j <;> simp [reduceSL,SpecialLinearGroup.coe_neg])
      rw [eqn]
      apply RingEquiv.ext
      intro x
      apply Subtype.ext
      change modularSlash (-1 : SL(2,ℤ))⁻¹ x.val=x.val
      rw [inv_neg,inv_one,modularSlash_negative_identity]

end OggCES.J0.CongruenceFourier

