import OggCES.PrincipalActionExactKernel
import Mathlib.FieldTheory.Relrank

/-! # The degree of a congruence fixed field over the level-one field -/

noncomputable section
namespace OggCES.J0.CongruenceFourier

open CongruenceSubgroup Matrix
open scoped MatrixGroups

private abbrev fixedInPrincipal (n : ℕ+) (H : Subgroup SL(2,ℤ)) :=
  FixedPoints.subfield (H.map (principalAction n).rangeRestrict) (principalFixed n)

private theorem fixedInPrincipal_map (n : ℕ+) (H : Subgroup SL(2,ℤ)) (level : Gamma n ≤ H) :
    (fixedInPrincipal n H).map (principalFixed n).subtype = slashFixed H := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ g hg
    let k : H.map (principalAction n).rangeRestrict :=
      ⟨(principalAction n).rangeRestrict g⁻¹, g⁻¹, H.inv_mem hg, rfl⟩
    have eqn : modularSlash (g⁻¹)⁻¹ y.val = y.val := congrArg Subtype.val (hy k)
    change modularSlash g y.val = y.val
    simpa only [inv_inv] using eqn
  · intro hx
    let y : principalFixed n := ⟨x,fun g hg ↦ hx g (level hg)⟩
    refine ⟨y,?_,rfl⟩
    rintro ⟨_,g,hg,rfl⟩
    apply Subtype.ext
    exact hx g⁻¹ (H.inv_mem hg)

private theorem fixedInPrincipal_finrank (n : ℕ+) (H : Subgroup SL(2,ℤ)) :
    Module.finrank (fixedInPrincipal n H) (principalFixed n) =
      Nat.card (H.map (principalAction n).rangeRestrict) := by
  let := Fintype.ofFinite (H.map (principalAction n).rangeRestrict)
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card _ _

/-- The index of the subgroup in the finite group acting on the principal
layer equals the degree of the corresponding fixed function field. -/
theorem slashFixed_relfinrank_image (n : ℕ+) (H : Subgroup SL(2,ℤ)) (level : Gamma n ≤ H) :
    (slashFixed ⊤).relfinrank (slashFixed H) = (H.map (principalAction n).rangeRestrict).index := by
  let φ := (principalAction n).rangeRestrict
  let S := H.map φ
  have inc : fixedInPrincipal n ⊤ ≤ fixedInPrincipal n H := by
    intro x hx g
    obtain ⟨h,_,eh⟩ := g.property
    exact hx ⟨g.val,h,Subgroup.mem_top _,eh⟩
  have product := Subfield.relfinrank_mul_finrank_top inc
  rw [fixedInPrincipal_finrank, fixedInPrincipal_finrank, Subgroup.map_top_of_surjective _
    (principalAction n).rangeRestrict_surjective, Subgroup.card_top] at product
  rw [← fixedInPrincipal_map n ⊤ le_top, ← fixedInPrincipal_map n H level, Subfield.relfinrank_map_map]
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S)) (product.trans S.index_mul_card.symm)

private theorem principal_image_negative (n : ℕ+) :
    (principalAction n).rangeRestrict (-1 : SL(2,ℤ)) = 1 := by
  apply Subtype.ext
  apply RingEquiv.ext
  intro x
  apply Subtype.ext
  change modularSlash (-1 : SL(2,ℤ))⁻¹ x.val = x.val
  rw [inv_neg, inv_one, modularSlash_negative_identity]

/-- The action has the same degree as the projective congruence group,
including at even levels and at levels one and two. -/
theorem slashFixed_relfinrank (n : ℕ+) (H : Subgroup SL(2,ℤ)) (level : Gamma n ≤ H) :
    (slashFixed ⊤).relfinrank (slashFixed H) =
      (H ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))).index := by
  let φ := (principalAction n).rangeRestrict
  let D := H ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))
  have left : H ≤ D := le_sup_left
  have right : Subgroup.zpowers (-1 : SL(2,ℤ)) ≤ D := le_sup_right
  have neg : (-1 : SL(2,ℤ)) ∈ D := right (Subgroup.mem_zpowers _)
  have ker : φ.ker ≤ D := by
    intro g hg
    have eqn : principalAction n g = 1 := congrArg Subtype.val (show φ g = 1 from hg)
    rcases (principalAction_eq_one_iff n g).mp eqn with one | minus
    · exact left (level one)
    · have red : reduceSL n (-1) = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [reduceSL, SpecialLinearGroup.coe_neg]
      have pos : g / (-1) ∈ Gamma n := by
        change reduceSL n (g / (-1)) = 1
        rw [map_div, minus, red, div_self']
      exact div_mul_cancel g (-1) ▸ D.mul_mem (left (level pos)) neg
  have same : D.map φ = H.map φ := by
    rw [show D = H ⊔ Subgroup.zpowers (-1 : SL(2,ℤ)) from rfl, Subgroup.map_sup,
      MonoidHom.map_zpowers, principal_image_negative, Subgroup.zpowers_one_eq_bot, sup_bot_eq]
  rw [slashFixed_relfinrank_image n H level]
  exact (congrArg Subgroup.index same.symm).trans
    (D.index_map_eq (principalAction n).rangeRestrict_surjective ker)

theorem gammaOne_fixed_degree (n : ℕ+) :
    (slashFixed ⊤).relfinrank (slashFixed (Gamma1 n)) =
      (Gamma1 n ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))).index := by
  apply slashFixed_relfinrank n
  intro g hg
  simp_all [Gamma1_mem, Gamma_mem]

end OggCES.J0.CongruenceFourier

