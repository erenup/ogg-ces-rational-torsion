import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Limits

/-! Recognition of a scheme covered by two opens as their pushout along
the intersection. -/

section
noncomputable section

namespace OggCES.J0.OpenDiagram

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {U V W X : Scheme.{0}} (l : W ⟶ U) (r : W ⟶ V)
  [IsOpenImmersion l] [IsOpenImmersion r]

theorem twoOpen_range (x : ↑(pushout (C := Scheme) l r)) :
    x ∈ Set.range (pushout.inl l r) ∨ x ∈ Set.range (pushout.inr l r) := by
  obtain ⟨i,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span l r) x
  rcases i with (_ | _ | _)
  · left
    let y₀ : W := y
    refine ⟨l y₀, ?_⟩
    exact (congrArg (fun h : W ⟶ pushout l r ↦ h y₀)
      (colimit.w (span l r) WalkingSpan.Hom.fst)).trans hy
  · exact Or.inl ⟨y,hy⟩
  · exact Or.inr ⟨y,hy⟩

theorem twoOpen_isIso {u : U ⟶ X} {v : V ⟶ X} [IsOpenImmersion u] [IsOpenImmersion v]
    (pb : IsPullback l r u v) (cover : ∀ x : X, x ∈ Set.range u ∨ x ∈ Set.range v) :
    IsIso (pushout.desc u v pb.w) := by
  let d := pushout.desc u v pb.w
  have left (x : U) : d (pushout.inl l r x) = u x :=
    congrArg (fun f : U ⟶ X ↦ f x) (pushout.inl_desc u v pb.w)
  have right (x : V) : d (pushout.inr l r x) = v x :=
    congrArg (fun f : V ⟶ X ↦ f x) (pushout.inr_desc u v pb.w)
  have mixed (x : U) (y : V) (h : u x = v y) : pushout.inl l r x = pushout.inr l r y := by
    obtain ⟨w,rfl,rfl⟩ := Scheme.exists_preimage_of_isPullback pb x y h
    simp only [← Scheme.Hom.comp_apply, pushout.condition]
  have inj : Function.Injective d := by
    intro x y h
    rcases twoOpen_range l r x with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
      rcases twoOpen_range l r y with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact congrArg _ (u.isOpenEmbedding.injective (by simpa only [left] using h))
    · exact mixed x y (by simpa only [left,right] using h)
    · exact (mixed y x (by simpa only [left,right] using h.symm)).symm
    · exact congrArg _ (v.isOpenEmbedding.injective (by simpa only [right] using h))
  have imm : IsOpenImmersion d := by
    apply IsOpenImmersion.of_openCover_source d (Scheme.IsLocallyDirected.openCover (span l r)) inj
    rintro (_ | _ | _)
    · change IsOpenImmersion (colimit.ι (span l r) .zero ≫ d)
      rw [← colimit.w (span l r) WalkingSpan.Hom.fst, Category.assoc]
      change IsOpenImmersion (l ≫ pushout.inl l r ≫ pushout.desc _ _ _)
      rw [pushout.inl_desc]
      infer_instance
    · exact (pushout.inl_desc u v pb.w).symm ▸ (inferInstance : IsOpenImmersion u)
    · exact (pushout.inr_desc u v pb.w).symm ▸ (inferInstance : IsOpenImmersion v)
  apply (isIso_iff_isOpenImmersion_and_epi_base d).mpr ⟨imm,(TopCat.epi_iff_surjective _).mpr ?_⟩
  intro x
  rcases cover x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact ⟨pushout.inl l r y,left y⟩
  · exact ⟨pushout.inr l r y,right y⟩

end OggCES.J0.OpenDiagram
