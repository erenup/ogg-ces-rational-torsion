import OggCES.DyadicCocycleExtension
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Sylow

/-! # Odd-index detection of dyadic coboundaries

Apply the group transfer to a character of the inverse image of a
subgroup in the central extension of the cocycle. On every scalar it is
the index power, which is invertible on a two-primary coefficient group. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
namespace FactorSet
variable {G A : Type*} [Group G] [CommGroup A]

theorem primitive_of_odd_index (ω : FactorSet G A) (two : IsPGroup 2 A)
    (H : Subgroup G) (odd : Odd H.index)
    (split : ∃ t, (ω.pull H.subtype).IsPrimitive t) : ∃ t, ω.IsPrimitive t := by
  obtain ⟨t,ht⟩ := split
  let K := H.comap ω.projection
  have onto : Function.Surjective ω.projection := fun x ↦ ⟨⟨x,1⟩,rfl⟩
  have ix : K.index=H.index := H.index_comap_of_surjective onto
  let _ : K.FiniteIndex := ⟨by obtain ⟨k,hk⟩ := odd; omega⟩
  let res : K →* H := {
    toFun := fun x ↦ ⟨x.val.base,x.property⟩
    map_one' := rfl
    map_mul' _ _ := rfl }
  let ϕ : K →* A := {
    toFun := fun x ↦ x.val.coeff*t (res x)
    map_one' := by change 1*t (res 1)=1; rw [map_one,primitive_one _ ht,one_mul]
    map_mul' x y := by
      change (x.val.coeff*y.val.coeff*ω.value x.val.base y.val.base)*t (res (x*y)) = _
      rw [map_mul]
      have e := ht (res x) (res y)
      change _ = t (res x*res y)*ω.value x.val.base y.val.base at e
      rw [show x.val.coeff*y.val.coeff*ω.value x.val.base y.val.base*t (res x*res y) =
        x.val.coeff*y.val.coeff*(t (res x*res y)*ω.value x.val.base y.val.base) by ac_rfl,← e]
      ac_rfl }
  let T := MonoidHom.transfer ϕ
  have onScalar (a : A) : T (ω.scalar a)=a^K.index := by
    have cent (k : ℕ) (y : ω.Extension) : y⁻¹*(ω.scalar a)^k*y=(ω.scalar a)^k := by
      calc
        _ = y⁻¹*((ω.scalar a)^k*y) := mul_assoc _ _ _
        _ = y⁻¹*(y*(ω.scalar a)^k) := by rw [((ω.scalar_commute a y).pow_left k).eq]
        _ = _ := inv_mul_cancel_left _ _
    rw [show T=MonoidHom.transfer ϕ from rfl,MonoidHom.transfer_eq_pow ϕ _ (fun k y _ ↦ cent k y)]
    change ((ω.scalar a)^K.index).coeff*t (res _) = _
    have val : ((ω.scalar a)^K.index).coeff=a^K.index := by rw [← map_pow]; rfl
    rw [val]
    have zeroBase (h : (ω.scalar a)^K.index∈K) : res ⟨_,h⟩=1 := by
      apply Subtype.ext
      change ω.projection ((ω.scalar a)^K.index)=1
      rw [map_pow]
      exact one_pow _
    rw [zeroBase,primitive_one _ ht,mul_one]
  have cop : Nat.Coprime 2 K.index := ix ▸ odd.coprime_two_left
  let E : A ≃* A := { two.powEquiv cop with map_mul' := fun _ _ ↦ mul_pow _ _ _ }
  apply ω.primitive_iff_retraction.mpr
  refine ⟨E.symm.toMonoidHom.comp T,fun a ↦ ?_⟩
  change E.symm (T (ω.scalar a))=a
  rw [onScalar]
  exact E.symm_apply_apply a

/-- A primitive on a Sylow two-subgroup suffices for the whole finite group. -/
theorem primitive_of_sylow_two [Finite G] (ω : FactorSet G A) (two : IsPGroup 2 A)
    (S : Sylow 2 G) (split : ∃ t, (ω.pull S.toSubgroup.subtype).IsPrimitive t) :
    ∃ t, ω.IsPrimitive t :=
  ω.primitive_of_odd_index two S.toSubgroup
    (Nat.not_even_iff_odd.mp (fun h ↦ S.not_dvd_index (even_iff_two_dvd.mp h))) split

end FactorSet
end OggCES.J0.DyadicCohomology

