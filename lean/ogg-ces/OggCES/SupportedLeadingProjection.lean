import OggCES.SupportedConstantSaturation

/-! Intrinsic leading-coefficient normalization on the saturated finite
Fourier layer. It takes values in the actual geometric fixed field. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function CongruenceSubgroup
open scoped MatrixGroups

def orbitLead (x : orbitTower) := orbitCoefficient x x.val.order

theorem orbitLead_val (x : orbitTower) : (orbitLead x:ℂ) = x.val.leadingCoeff :=
  HahnSeries.leadingCoeff_eq.symm

theorem orbitLead_constant (c : algebraicConstants) : orbitLead (orbitConstant c) = c := by
  apply Subtype.ext
  rw [orbitLead_val]
  exact HahnSeries.leadingCoeff_of_single

theorem orbitLead_mul (x y : orbitTower) : orbitLead (x*y) = orbitLead x * orbitLead y := by
  apply Subtype.ext
  simp only [orbitLead_val,Subfield.coe_mul,IntermediateField.coe_mul,HahnSeries.leadingCoeff_mul]

theorem orbitLead_one : orbitLead 1 = 1 := by
  apply Subtype.ext
  rw [orbitLead_val]
  exact HahnSeries.leadingCoeff_one

theorem orbitLead_ne {x : orbitTower} (nx : x ≠ 0) : orbitLead x ≠ 0 := by
  intro e
  apply nx
  apply Subtype.ext
  exact HahnSeries.leadingCoeff_eq_zero.mp ((orbitLead_val x).symm.trans (congrArg Subtype.val e))

theorem orbitLead_galois (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) {x : orbitTower} (nx : x ≠ 0) :
    orbitLead (orbitGalois σ x) = σ (orbitLead x) := by
  have ny := (map_ne_zero (orbitGalois σ)).mpr nx
  have ord : (orbitGalois σ x).val.order = x.val.order := by
    apply le_antisymm
    · apply HahnSeries.order_le_of_coeff_ne_zero
      have n := (map_ne_zero σ).mpr (orbitLead_ne nx)
      intro e
      apply n
      apply Subtype.ext
      exact (congrArg Subtype.val (orbitGalois_coeff σ x x.val.order)).symm.trans e
    · apply HahnSeries.order_le_of_coeff_ne_zero
      intro e
      apply orbitLead_ne ny
      change orbitCoefficient (orbitGalois σ x) _ = 0
      rw [orbitGalois_coeff,show orbitCoefficient x (orbitGalois σ x).val.order=0 from Subtype.ext e,map_zero]
  rw [orbitLead,ord,orbitGalois_coeff]
  rfl

theorem constant_of_rootOfUnity {n : ℕ} (hn : 0 < n) {x : orbitTower} (h : x^n=1) :
    orbitConstant (orbitLead x) = x := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let ζ := algebraicPhase (⟨n,hn⟩ : ℕ+)
  have prim : IsPrimitiveRoot (orbitConstant ζ) n :=
    ((RationalTranslation.phase_primitive hn).map_of_injective (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient))
      HahnSeries.C_injective).of_map_of_injective (f := orbitTower.subtype) Subtype.val_injective
  obtain ⟨j,_,e⟩ := prim.eq_pow_of_pow_eq_one h
  rw [← e,show (orbitConstant ζ)^j = orbitConstant (ζ^j) from (map_pow orbitConstantHom ζ j).symm,
    orbitLead_constant]

namespace FiniteArithmeticSupport

variable (S : FiniteArithmeticSupport) (M : ℕ)
  (inside : ∀ x : S.field, orbitConstant (orbitLead x.val) ∈ S.field)

def leadElement (inside : ∀ x : S.field, orbitConstant (orbitLead x.val) ∈ S.field) (x : S.field) : S.E M :=
  ⟨⟨_,inside x⟩,(S.mem_E_iff M _).2 (fun g _ ↦ by
    have e := congrArg orbitIntoTower (orbitGeometric_constant g⁻¹ (orbitLead x.val))
    rw [orbitGeometric_inclusion] at e
    simpa only [modularGroupAction,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using e)⟩

def leadL : S.fieldˣ →* (S.E M)ˣ where
  toFun x := Units.mk0 (S.leadElement M inside x.val) (by
    intro h
    have e : orbitConstant (orbitLead x.val.val) = 0 := congrArg (fun v : S.E M ↦ v.val.val) h
    exact orbitLead_ne (fun z ↦ x.ne_zero (Subtype.ext z)) ((map_eq_zero orbitConstantHom).mp e))
  map_one' := Units.ext (Subtype.ext (Subtype.ext (by
    change orbitConstant (orbitLead 1) = 1
    rw [orbitLead_one]; exact map_one orbitConstantHom)))
  map_mul' x y := Units.ext (Subtype.ext (Subtype.ext (by
    change orbitConstant (orbitLead (x.val.val*y.val.val)) = _
    rw [orbitLead_mul]; exact map_mul orbitConstantHom _ _)))

def leadE := (S.leadL M inside).comp (Units.map (algebraMap (S.E M) S.field).toMonoidHom)

theorem lead_idem (a : (S.E M)ˣ) : S.leadE M inside (S.leadE M inside a) = S.leadE M inside a := by
  apply Units.ext; apply Subtype.ext; apply Subtype.ext
  exact congrArg orbitConstant (orbitLead_constant _)

theorem lead_root {n : ℕ} (hn : 0 < n) (a : (S.E M)ˣ) (h : a^n=1) :
    S.leadE M inside a = a := by
  apply Units.ext; apply Subtype.ext; apply Subtype.ext
  exact constant_of_rootOfUnity hn (congrArg (fun v : (S.E M)ˣ ↦ v.val.val.val) h)

theorem lead_equivariant {M : ℕ} (hm : 0 < M) (g : S.E M ≃ₐ[S.K hm] S.E M) (a : (S.E M)ˣ) :
    S.leadE M inside (Units.map g.toMonoidHom a) = Units.map g.toMonoidHom (S.leadE M inside a) := by
  apply Units.ext; apply Subtype.ext; apply Subtype.ext
  change orbitConstant (orbitLead (g a.val).val.val) = (g (S.leadElement M inside a.val.val)).val.val
  rw [← S.lift_apply hm g,← S.lift_apply hm g,orbitLead_galois (S.lift hm g)
    (fun z ↦ a.ne_zero (Subtype.ext (Subtype.ext z)))]
  exact (orbitGalois_constant _ _).symm

end FiniteArithmeticSupport
end OggCES.J0.CongruenceFourier
