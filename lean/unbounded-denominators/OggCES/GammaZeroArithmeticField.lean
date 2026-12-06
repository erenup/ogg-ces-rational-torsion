module

public import OggCES.LevelOneTowerFixedField
public import OggCES.GlobalTateCenter

/-! The arithmetic Γ₀(N) fixed field of the complete Fourier tower
is the Fourier function field of the normalized two-coordinate curve. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open WeakOrbit CongruenceSubgroup
open scoped MatrixGroups

theorem algebraicAt_coordinate : algebraicAt one_pos (GlobalTate.j algebraicConstants) = jValue.val := by
  simpa only [jAtWidth, IntegralFourier.substitute_one, GlobalTate.j] using algebraicAt_j one_pos

theorem algebraicAt_dilated {N : ℕ} (hn : 0 < N) :
    algebraicAt one_pos (GlobalTate.jN algebraicConstants N hn.ne') = (dilatedJGenerator N hn).value.val := by
  change laurentAt one_pos (LaurentEquation.change _ (jAtWidth algebraicConstants N hn)) = _
  rw [change_j, laurentAt_dilated]

theorem gammaZero_arithmetic_field {N : ℕ} (hn : 0 < N) :
    (slashFixed (Gamma0 N)).map tower.subtype =
      (GlobalTate.field algebraicConstants N hn.ne').toSubfield.map (algebraicAt one_pos) := by
  have constImage : (algebraicAt one_pos) '' (Set.range (algebraMap algebraicConstants (LaurentSeries algebraicConstants))) =
      Set.range (fun c : algebraicConstants ↦ (HahnSeries.C (c:ℂ) : PuiseuxAmbient)) := by
    have hc : algebraMap algebraicConstants (LaurentSeries algebraicConstants) = HahnSeries.C :=
      RingHom.ext (LaurentSeries.algebraMap_apply algebraicConstants)
    rw [hc]
    ext x
    constructor
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩
      exact ⟨c,(algebraicAt_C one_pos c).symm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨_,⟨c,rfl⟩,algebraicAt_C one_pos c⟩
  rw [gammaZero_fixed_field hn, RingHom.map_field_closure, Set.image_union, Set.image_singleton]
  change Subfield.closure (((slashFixed ⊤).map tower.subtype : Set _) ∪ {(dilatedJGenerator N hn).value.val}) = _
  rw [levelOne_fixed_field, Subfield.closure_union, Subfield.closure_eq, algebraicJField,
    GlobalTate.field, JFourier.generatedField, IntermediateField.adjoin_toSubfield, RingHom.map_field_closure,
    Set.image_union, constImage, Set.image_insert_eq, Set.image_singleton]
  change _ = Subfield.closure (_ ∪ {algebraicAt one_pos (GlobalTate.j algebraicConstants),
    algebraicAt one_pos (GlobalTate.jN algebraicConstants N hn.ne')})
  rw [algebraicAt_coordinate, algebraicAt_dilated, Subfield.closure_union, Subfield.closure_union,
    sup_assoc, ← Subfield.closure_union, Set.singleton_union]

end OggCES.J0.CongruenceFourier

