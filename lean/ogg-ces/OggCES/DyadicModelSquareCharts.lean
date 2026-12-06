import OggCES.DyadicSquareRefinement
import OggCES.DyadicFrameRadicand
import OggCES.SquareChartBaseChange
import OggCES.DyadicAffineReduction
import OggCES.DyadicUnitGluing
import Definitions.Def_AlgebraicCurve_SemistableModel

/-! # Square charts from one scalar on the mod-four fibre of an integral scheme -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve.SemistableModel TopologicalSpace
open OggCES.DyadicPicard
namespace OggCES.DyadicCover

local prefix:max "↧" => CommRingCat.of
variable {X : Scheme.{0}} {B₀ A₀ : Type} [CommRing B₀] [CommRing A₀]

def baseScalarOn (m : X ⟶ Spec ↧B₀) (U : X.Opens) : B₀ →+* Γ(X,U) :=
  (restrictSection le_top).comp (m.appTop.hom.comp (Scheme.ΓSpecIso ↧B₀).inv.hom)

def baseChangeScalar (m : X ⟶ Spec ↧B₀) (π : B₀ →+* A₀) :
    B₀ →+* Γ(pullback m (Spec.map (CommRingCat.ofHom π)),⊤) :=
  (((Scheme.ΓSpecIso ↧A₀).inv ≫ (pullback.snd m (Spec.map (CommRingCat.ofHom π))).appTop).hom).comp π

set_option backward.isDefEq.respectTransparency.types false in
/-- The restriction of a scalar to an open commutes with arbitrary affine
change of base. -/
theorem baseScalarOn_reduces (m : X ⟶ Spec ↧B₀) (π : B₀ →+* A₀) (U : X.Opens) (r : B₀) :
    let F := pullback.fst m (Spec.map (CommRingCat.ofHom π))
    (F.app U).hom (baseScalarOn m U r) =
      restrictSection (X := pullback m (Spec.map (CommRingCat.ofHom π))) (le_top : F ⁻¹ᵁ U ≤ ⊤)
        (baseChangeScalar m π r) := by
  intro F
  let base := (Scheme.ΓSpecIso ↧B₀).inv
  let f := m
  let q := CommRingCat.ofHom π
  have diag : F ≫ f = (pullback.snd m (Spec.map q)) ≫ Spec.map q := pullback.condition
  have topEq : (base ≫ f.appTop) ≫ F.appTop = CommRingCat.ofHom (baseChangeScalar m π) := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, diag, Scheme.Hom.comp_appTop]
    change base ≫ (Spec.map q).appTop ≫ (pullback.snd m (Spec.map q)).appTop =
      (q ≫ (Scheme.ΓSpecIso ↧A₀).inv) ≫ (pullback.snd m (Spec.map q)).appTop
    rw [Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have topValue := congrArg (fun α : ↧B₀ ⟶ Γ(pullback m (Spec.map q),⊤) ↦ α.hom r) topEq
  let ρ := restrictSection (X := pullback m (Spec.map q)) (le_top : F ⁻¹ᵁ U ≤ ⊤)
  have nat := congrArg (fun α : Γ(X,⊤) ⟶ Γ(pullback m (Spec.map q),F ⁻¹ᵁ U) ↦ α.hom ((base ≫ f.appTop).hom r))
    (F.naturality (homOfLE (le_top : U ≤ ⊤)).op)
  exact nat.trans (congrArg ρ topValue)

set_option backward.isDefEq.respectTransparency.types false in
/-- If the unit coefficients of a meromorphic square class agree with a
single base scalar times squares modulo four, its scalar twist has integral
square charts at every point. -/
theorem local_square_charts_of_mod_four [IsIntegral X] (m : X ⟶ Spec ↧B₀)
    (V : X.OrderedAffineCover) (u : ∀ i, (Γ(X,V.U i))ˣ) (g : X.functionFieldˣ)
    (meromorphic : ∀ (i : V.ι) (η : genericPoint X ∈ V.U i), ∃ h : X.functionFieldˣ,
      g = h^2 * genericUnit η (u i)) (c : B₀ˣ) :
    let π := Ideal.Quotient.mk (Ideal.span {(4:B₀)})
    let Y := pullback m (Spec.map (CommRingCat.ofHom π))
    let F := pullback.fst m (Spec.map (CommRingCat.ofHom π))
    (∀ i, ∃ b : (Γ(Y,F ⁻¹ᵁ V.U i))ˣ, (F.app (V.U i)).hom (u i).val =
      restrictSection (X := Y) (le_top : F ⁻¹ᵁ V.U i ≤ ⊤) (baseChangeScalar m π c.val) * b.val^2) →
    HasLocalSquareCharts (baseToFunctionField m (c⁻¹).val * g.val) := by
  intro π Y F lift
  let a := baseToFunctionField m (c⁻¹).val * g.val
  classical
  have : IsClosedImmersion F := by
    change IsClosedImmersion (Limits.pullback.fst m
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(4:B₀)})))))
    exact MorphismProperty.pullback_fst _ _ (IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(4:B₀)}))) Ideal.Quotient.mk_surjective)
  have localChart (x : X) : ∃ W : X.affineOpens, x ∈ (W : X.Opens) ∧ HasSquareChart a W := by
    have covered : x ∈ ⨆ i, V.U i := by rw [V.iSup_eq_top]; trivial
    obtain ⟨i,hx⟩ := Opens.mem_iSup.mp covered
    let U := V.U i
    let q := (F.app U).hom
    let d := Units.map (baseScalarOn m U).toMonoidHom c
    let u' := d⁻¹ * u i
    obtain ⟨b,hb⟩ := lift i
    obtain ⟨s,hs⟩ := F.app_surjective U (V.isAffineOpen i) b.val
    have bu : Units.map q.toMonoidHom (u i) = Units.map q.toMonoidHom d * b^2 := by
      apply Units.ext
      change q (u i).val = q (baseScalarOn m U c.val) * b.val^2
      rw [baseScalarOn_reduces]
      exact hb
    have sq : q u'.val = q (s^2) := by
      have eu : Units.map q.toMonoidHom u' = b^2 := by
        change Units.map q.toMonoidHom (d⁻¹ * u i) = _
        rw [map_mul,map_inv,bu,inv_mul_cancel_left]
      rw [map_pow,show q s = b.val from hs]
      exact congrArg Units.val eu
    have eqmod := eq_mod_of_equal_on_closed_base_change m 4 (V.isAffineOpen i) u'.val (s^2) sq
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eqmod)
    have equal : u'.val = s^2+4*w := by
      calc u'.val = s^2 + (u'.val - s^2) := by ring
           _ = _ := congrArg (s^2 + ·) hw
    have η : genericPoint X ∈ U := (genericPoint_specializes x).mem_open U.isOpen hx
    obtain ⟨h,hh⟩ := meromorphic i η
    let germ := (X.presheaf.germ U (genericPoint X) η).hom
    have inv : germ (d⁻¹).val = baseToFunctionField m (c⁻¹).val :=
      X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (genericPoint X) η _
    apply exists_square_chart_of_lift (V.isAffineOpen i) x hx a h.val h.ne_zero u' s w equal η
    change baseToFunctionField m (c⁻¹).val * g.val = h.val^2 * germ (d⁻¹ * u i).val
    rw [← inv, hh, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mul, map_mul]
    change germ (d⁻¹).val * (h.val^2 * germ (u i).val) = h.val^2 * (germ (d⁻¹).val * germ (u i).val)
    ring
  exact localChart

end OggCES.DyadicCover
