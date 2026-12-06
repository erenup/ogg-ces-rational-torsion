module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! Descent of cartesian squares along open diagrams of schemes. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.OpenDiagram

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {J : Type} [Category.{0} J] [Quiver.IsThin J] {X Y : J ⥤ Scheme.{0}}
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (X.map f)]
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (Y.map f)]
  [(X ⋙ Scheme.forget).IsLocallyDirected] [(Y ⋙ Scheme.forget).IsLocallyDirected]

/-- Cartesian restriction maps identify each chart with the preimage of the
corresponding chart in the glued target. -/
theorem chart_pullback (τ : X ⟶ Y) (hτ : NatTrans.Equifibered τ) (i : J) :
    IsPullback (τ.app i) (colimit.ι X i) (colimit.ι Y i) (colimMap τ) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (by simp) (TopologicalSpace.Opens.coe_inj.mp ?_)
  change (colimMap τ) ⁻¹' Set.range (colimit.ι Y i) = Set.range (colimit.ι X i)
  ext x
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨j,v,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective X x
    have eqn : colimit.ι Y i u = colimit.ι Y j (τ.app j v) := by
      simpa only [← Scheme.Hom.comp_apply, ι_colimMap] using hu
    obtain ⟨k,f,g,w,_,hw⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff Y).mp eqn
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback (hτ g) v w hw.symm
    use X.map f z
    rw [← hz]
    simp only [← Scheme.Hom.comp_apply, colimit.w]
  · rintro ⟨v,rfl⟩
    use τ.app i v
    simp only [← Scheme.Hom.comp_apply, ι_colimMap]

/-- Fiber product squares for the charts of two open diagrams glue to a
fiber product square for their colimits. -/
theorem glued_pullback (τ : X ⟶ Y) {S T : Scheme.{0}}
    (sx : colimit X ⟶ S) (sy : colimit Y ⟶ T) (b : S ⟶ T)
    (h : ∀ i, IsPullback (τ.app i) (colimit.ι X i ≫ sx) (colimit.ι Y i ≫ sy) b) :
    IsPullback (colimMap τ) sx sy b := by
  have hτ : NatTrans.Equifibered τ := by
    intro i j f
    apply IsPullback.of_right (h₁₂ := colimit.ι X j ≫ sx) (h₂₂ := colimit.ι Y j ≫ sy) _ (τ.naturality f) (h j).flip
    simpa only [colimit.w_assoc] using (h i).flip
  apply Scheme.isPullback_of_openCover _ _ _ _ (Scheme.IsLocallyDirected.openCover Y)
  intro i
  let p := (chart_pullback τ hτ i).flip
  change IsPullback (pullback.snd (colimMap τ) (colimit.ι Y i))
    (pullback.fst (colimMap τ) (colimit.ι Y i) ≫ sx) (colimit.ι Y i ≫ sy) b
  exact (h i).of_iso p.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end OggCES.J0.OpenDiagram
