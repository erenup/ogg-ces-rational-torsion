module

public import OggCES.TowerModularAction
public import OggCES.CongruenceTowerConjugation

/-! Compatibility of the genuine arithmetic slash action with integral
parabolic translation and complex conjugation. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open UpperHalfPlane TraceCongruence ModularForm Function ReflectedFourier
open scoped MatrixGroups

/-- The character induced by translation by an integer at every width. -/
def integralCharacter (a : ℤ) : cuspCharacters :=
  ⟨translationCharacter^a,by
    change (translationCharacter^a) (Multiplicative.ofAdd (1:ℚ)) = 1
    rw [MonoidHom.zpow_apply]
    suffices translationCharacter (Multiplicative.ofAdd (1:ℚ)) = 1 by rw [this,one_zpow]
    apply Units.ext
    simpa [RationalTranslation.phase,Periodic.qParam] using char_at_width (w := 1) 1⟩

def TowerGenerator.translate (i : TowerGenerator) (a : ℤ) : TowerGenerator :=
  ⟨i.width,i.f ∣[(0:ℤ)] (ModularGroup.T^a),congruence_slash i.modular _,rotate (unitAt i.width.property a) i.fourier,
    i.represents.integral_translate i.width.property a⟩

theorem TowerGenerator.translate_value (i : TowerGenerator) (a : ℤ) :
    towerAutomorphism (integralCharacter a) i.value = (i.translate a).value :=
  Subtype.ext (embed_rotate i.width.property a i.fourier)

def TowerGenerator.reflect (i : TowerGenerator) : TowerGenerator :=
  ⟨i.width,i.f ∣[(0:ℤ)] J,congruence_reflect i.modular,conjugateFraction i.fourier,i.represents.reflect⟩

theorem TowerGenerator.reflect_value (i : TowerGenerator) :
    towerConjugation i.value = i.reflect.value :=
  Subtype.ext (embed_conjugate i.width.property i.fourier)

/-- The right slash by Tᵃ is the Fourier character at every width,
on every element of the generated field. -/
theorem modularSlash_parabolic (a : ℤ) : modularSlash (ModularGroup.T^a) = towerAutomorphism (integralCharacter a) := by
  apply RingEquiv.toRingHom_injective
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top TowerGenerator.generate
  rintro _ ⟨i,rfl⟩
  change modularSlash _ i.value = towerAutomorphism _ i.value
  rw [modularSlash_value,TowerGenerator.translate_value]
  exact TowerGenerator.value_eq_of_function_eq _ _ rfl

/-- Reflection carries slash by JgJ to slash by g. Together with the
involution law this is the GL₂(ℤ) conjugation relation on the entire tower. -/
theorem modularSlash_reflection (g : SL(2,ℤ)) (x : tower) :
    modularSlash g (towerConjugation x) = towerConjugation (modularSlash (conjugateMatrix g) x) := by
  have eqn : (modularSlash g).toRingHom.comp towerConjugation.toRingHom =
      towerConjugation.toRingHom.comp (modularSlash (conjugateMatrix g)).toRingHom := by
    apply RingHom.eq_of_eqOn_of_field_closure_eq_top TowerGenerator.generate
    rintro _ ⟨i,rfl⟩
    change modularSlash g (towerConjugation i.value) = towerConjugation (modularSlash (conjugateMatrix g) i.value)
    rw [TowerGenerator.reflect_value,modularSlash_value,modularSlash_value,TowerGenerator.reflect_value]
    apply TowerGenerator.value_eq_of_function_eq
    exact slash_exchange 0 i.f g
  exact DFunLike.congr_fun eqn x

end OggCES.J0.CongruenceFourier
