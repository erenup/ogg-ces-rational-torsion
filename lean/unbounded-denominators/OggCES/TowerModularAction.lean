module

public import OggCES.GeneratorRelations
public import OggCES.TowerSlashRelations

/-! The weight-zero slash action of the integral modular group on the entire
arithmetic Fourier tower. -/
@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open ModularForm
open scoped MatrixGroups

theorem exists_slash (g : SL(2,ℤ)) :
    ∃! f : tower →+* tower, ∀ i : TowerGenerator, f i.value = (i.slash g).value :=
  extend_generators _ _ TowerGenerator.generate fun _ s P ↦ TowerGenerator.slash_relation_iff g s P

def modularSlashHom (g : SL(2,ℤ)) : tower →+* tower := (exists_slash g).exists.choose

private theorem slashHom_value (g : SL(2,ℤ)) (i : TowerGenerator) :
    modularSlashHom g i.value = (i.slash g).value := (exists_slash g).exists.choose_spec i

private theorem ext_tower {f g : tower →+* tower}
    (e : ∀ i : TowerGenerator, f i.value = g i.value) : f = g := by
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top TowerGenerator.generate
  rintro _ ⟨i, rfl⟩
  exact e i

private theorem slashHom_one : modularSlashHom 1 = RingHom.id tower := by
  apply ext_tower
  intro i
  rw [slashHom_value]
  apply TowerGenerator.value_eq_of_function_eq
  simp [TowerGenerator.slash_f, SlashAction.slash_one]

private theorem slashHom_mul (g h : SL(2,ℤ)) :
    modularSlashHom (g*h) = (modularSlashHom h).comp (modularSlashHom g) := by
  apply ext_tower
  intro i
  simp only [RingHom.comp_apply, slashHom_value]
  apply TowerGenerator.value_eq_of_function_eq
  simp only [TowerGenerator.slash_f, SlashAction.slash_mul]

/-- The action by slash is a right action. -/
def modularSlash (g : SL(2,ℤ)) : tower ≃+* tower :=
  RingEquiv.ofRingHom (modularSlashHom g) (modularSlashHom g⁻¹)
    (by rw [← slashHom_mul, inv_mul_cancel, slashHom_one])
    (by rw [← slashHom_mul, mul_inv_cancel, slashHom_one])

@[simp] theorem modularSlash_value (g : SL(2,ℤ)) (i : TowerGenerator) :
    modularSlash g i.value = (i.slash g).value := slashHom_value g i

@[simp] theorem modularSlash_one (x : tower) : modularSlash 1 x = x :=
  RingHom.congr_fun slashHom_one x

theorem modularSlash_mul (g h : SL(2,ℤ)) (x : tower) :
    modularSlash (g*h) x = modularSlash h (modularSlash g x) :=
  RingHom.congr_fun (slashHom_mul g h) x

/-- Inversion converts the slash right action to a homomorphism. -/
def modularGroupAction : SL(2,ℤ) →* (tower ≃+* tower) where
  toFun g := modularSlash g⁻¹
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp only [mul_inv_rev, modularSlash_mul]; rfl

end OggCES.J0.CongruenceFourier
