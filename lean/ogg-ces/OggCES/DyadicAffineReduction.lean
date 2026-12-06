import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Detecting affine congruences on the closed base change of a curve -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace OggCES.DyadicPicard
local prefix:max "↧" => CommRingCat.of

set_option backward.isDefEq.respectTransparency.types false in
private theorem fromSpec_appLE_self {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V) :
    hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso Γ(X,V)).inv := by
  rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  change _ ≫ (Spec Γ(X,V)).presheaf.map (𝟙 _) = _
  rw [(Spec Γ(X,V)).presheaf.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in
/-- Equality of two regular functions on the closed base change modulo n
implies their equality in the quotient of the actual affine section ring.
The test scheme is the spectrum of that affine quotient itself. -/
theorem eq_mod_of_equal_on_closed_base_change {R : Type} [CommRing R]
    {X : Scheme.{0}} (f : X ⟶ Spec ↧R) (n : ℕ) {V : X.Opens} (hV : IsAffineOpen V)
    (a b : Γ(X,V))
    (equal : (pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(n:R)}))))).app V a =
      (pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(n:R)}))))).app V b) :
    Ideal.Quotient.mk (Ideal.span {(n:Γ(X,V))}) a = Ideal.Quotient.mk _ b := by
  let I := Ideal.span {(n:R)}
  let J := Ideal.span {(n:Γ(X,V))}
  let Q := Γ(X,V) ⧸ J
  let q := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let s := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let t := pullback.fst f s
  let u := ((Scheme.ΓSpecIso ↧R).inv ≫ f.appLE ⊤ V le_top).hom
  have maps : I ≤ J.comap u := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change u n ∈ J
    rw [map_natCast]
    exact Ideal.mem_span_singleton_self _
  let u' := Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp u)
    (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (maps hr))
  let j := Spec.map q ≫ hV.fromSpec
  have jle : ⊤ ≤ j ⁻¹ᵁ V := by simp [j, hV.fromSpec_preimage_self]
  have basal : Spec.map (CommRingCat.ofHom u) = hV.fromSpec ≫ f := by
    change Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso ↧R).inv ≫ f.appLE ⊤ V le_top).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
      IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV le_top]
  have compat : j ≫ f = Spec.map (CommRingCat.ofHom u') ≫ s := by
    change (Spec.map q ≫ hV.fromSpec) ≫ f = _
    rw [Category.assoc, ← basal]
    change Spec.map q ≫ Spec.map (CommRingCat.ofHom u) =
      Spec.map (CommRingCat.ofHom u') ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    rfl
  let l := pullback.lift j (Spec.map (CommRingCat.ofHom u')) compat
  have triangle : l ≫ t = j := pullback.lift_fst _ _ _
  have lj : (⊤ : (Spec ↧Q).Opens) ≤ (l ≫ t) ⁻¹ᵁ V := triangle.symm ▸ jle
  have ht : (l ≫ t).appLE V ⊤ lj a = (l ≫ t).appLE V ⊤ lj b := by
    rw [Scheme.Hom.comp_appLE]
    exact congrArg (l.appLE (t ⁻¹ᵁ V) ⊤ lj).hom equal
  have je : (j.appLE V ⊤ jle) a = (j.appLE V ⊤ jle) b := by
    simpa only [triangle] using ht
  have eval : j.appLE V ⊤ jle ≫ (Scheme.ΓSpecIso ↧Q).hom = q := by
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map q) hV.fromSpec V ⊤ ⊤ hV.fromSpec_preimage_self.ge le_top,
      fromSpec_appLE_self,
      show (Spec.map q).appLE ⊤ ⊤ le_top = (Spec.map q).appTop from Scheme.Hom.appLE_eq_app _,
      Category.assoc, Scheme.ΓSpecIso_naturality]
    exact (Scheme.ΓSpecIso Γ(X,V)).inv_hom_id_assoc q
  have result := congrArg ((Scheme.ΓSpecIso ↧Q).hom).hom je
  change (j.appLE V ⊤ jle ≫ (Scheme.ΓSpecIso ↧Q).hom) a =
    (j.appLE V ⊤ jle ≫ (Scheme.ΓSpecIso ↧Q).hom) b at result
  rwa [eval] at result

end OggCES.DyadicPicard

