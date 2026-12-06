import OggCES.DyadicQuaternionPresentation
import Mathlib.GroupTheory.PGroup

/-! # Recognizing a quaternion group from its two cosets -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
variable {P : Type*} [Group P] [Finite P]

theorem quaternion_equiv_of_two_cosets (C : Subgroup P) [IsCyclic C] (y : P)
    (outside : y∉C) (cover : ∀ z : P, z∈C ∨ y⁻¹*z∈C)
    (reverses : ∀ x ∈ C, x*y=y*x⁻¹)
    (square : y^2∈C) (nontriv : y^2≠1) (four : (y^2)^2=1)
    (unique : ∀ x z : P, x^2=1 → z^2=1 → x≠1 → z≠1 → x=z) :
    ∃ n : ℕ, 0<n ∧ Nonempty (QuaternionGroup n ≃* P) := by
  obtain ⟨a,gen⟩ := IsCyclic.exists_generator (α:=C)
  let w : C := ⟨y^2,square⟩
  have ow : orderOf w=2 := orderOf_eq_prime (Subtype.ext four) (fun h ↦ nontriv (congrArg Subtype.val h))
  have even : 2∣Nat.card C := ow ▸ orderOf_dvd_natCard w
  obtain ⟨n,card⟩ := even
  have pos : 0<n := by have := Nat.card_pos (α:=C); omega
  have ord : orderOf a.val=2*n := by rw [Subgroup.orderOf_coe,orderOf_eq_card_of_forall_mem_zpowers gen,card]
  have period : a.val^(2*n)=1 := by simpa only [← ord] using pow_orderOf_eq_one a.val
  have nonhalf : a.val^n≠1 := by
    intro h
    have dv := orderOf_dvd_of_pow_eq_one h
    rw [ord] at dv
    have := Nat.le_of_dvd pos dv
    omega
  have sq : y^2=a.val^n := unique _ _ four (by rw [← pow_mul,mul_comm n,period]) nontriv nonhalf
  let f := quaternionLift a.val y period sq (reverses a.val a.property)
  have power {z : P} (mem : z∈C) : ∃ i : ℤ, a.val^i=z := by
    obtain ⟨i,ei⟩ := gen ⟨z,mem⟩
    exact ⟨i,congrArg Subtype.val ei⟩
  have onto : Function.Surjective f := by
    intro z
    rcases cover z with mem | mem
    · obtain ⟨i,hi⟩ := power mem
      exact ⟨.a i,(quaternionLift_a_int _ _ _ _ _ i).trans hi⟩
    · obtain ⟨i,hi⟩ := power mem
      exact ⟨.xa i,(quaternionLift_xa_int _ _ _ _ _ i).trans (by rw [hi,mul_inv_cancel_left])⟩
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one _).mpr
    rintro (i|i)
    · obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
      intro h
      rw [show f (.a j)=_ from quaternionLift_a_int _ _ _ _ _ j,zpow_eq_one_iff_modEq,ord] at h
      have zero : (j : ZMod (2*n))=0 := by simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
      rw [zero,QuaternionGroup.a_zero]
    · obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
      intro h
      rw [show f (.xa j)=_ from quaternionLift_xa_int _ _ _ _ _ j] at h
      exact (outside ((eq_inv_of_mul_eq_one_left h) ▸ C.inv_mem (C.zpow_mem a.property j))).elim
  exact ⟨n,pos,⟨MulEquiv.ofBijective f ⟨inj,onto⟩⟩⟩

end OggCES.J0.DyadicCohomology

