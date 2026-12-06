import OggCES.DyadicCurveNormalization
import OggCES.KummerRadicandEquiv

/-! # Normalization is invariant under a meromorphic square change of radicand -/

noncomputable section
namespace OggCES.DyadicCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- An isomorphism of the generic objects over X induces an isomorphism of
their relative normalizations over X. Both triangles with the original
objects are retained. -/
theorem exists_normalization_iso_of_source_iso {S T X : Scheme.{0}} (f : S ⟶ X) (g : T ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (e : S ≅ T) (compatible : e.hom ≫ g = f) :
    ∃ E : f.normalization ≅ g.normalization, E.hom ≫ g.fromNormalization = f.fromNormalization ∧
      f.toNormalization ≫ E.hom = e.hom ≫ g.toNormalization := by
  have back : e.inv ≫ f = g := by rw [← compatible, e.inv_hom_id_assoc]
  let p := f.normalizationDesc (e.hom ≫ g.toNormalization) g.fromNormalization (by simp [compatible])
  let q := g.normalizationDesc (e.inv ≫ f.toNormalization) f.fromNormalization (by simp [back])
  have pf : p ≫ g.fromNormalization = f.fromNormalization := by simp [p]
  have qg : q ≫ f.fromNormalization = g.fromNormalization := by simp [q]
  have tp : f.toNormalization ≫ p = e.hom ≫ g.toNormalization := by simp [p]
  have tq : g.toNormalization ≫ q = e.inv ≫ f.toNormalization := by simp [q]
  have pq : p ≫ q = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
    · rw [← Category.assoc, tp, Category.assoc, tq, e.hom_inv_id_assoc, Category.comp_id]
    · rw [Category.assoc, qg, pf]
    · exact Category.id_comp _
  have qp : q ≫ p = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization
    · rw [← Category.assoc, tq, Category.assoc, tp, e.inv_hom_id_assoc, Category.comp_id]
    · rw [Category.assoc, pf, qg]
    · exact Category.id_comp _
  exact ⟨⟨p,q,pq,qp⟩,pf,tp⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- This applies to the genuine schematic normalization over the whole
integral base, even on the dyadic fibre. -/
theorem normalization_iso_of_square_factor {X : Scheme.{0}} [IsIntegral X]
    (a b : X.functionField) (h : X.functionFieldˣ) (hab : a = h.val^2 * b) :
    ∃ E : (genericMap a).normalization ≅ (genericMap b).normalization,
      E.hom ≫ (genericMap b).fromNormalization = (genericMap a).fromNormalization := by
  obtain ⟨e,_,_⟩ := OggCES.Kummer.exists_rescale_equiv 2 a b h hab
  let α : Spec (CommRingCat.of (genericAlgebra a)) ≅ Spec (CommRingCat.of (genericAlgebra b)) :=
    Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  have comm : CommRingCat.ofHom (algebraMap X.functionField (genericAlgebra b)) ≫
      CommRingCat.ofHom e.symm.toRingHom = CommRingCat.ofHom (algebraMap X.functionField (genericAlgebra a)) := by
    ext x
    exact e.symm.commutes x
  have compatible : α.hom ≫ genericMap b = genericMap a := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField (genericAlgebra b))) ≫ _ = _
    rw [← Spec.map_comp_assoc, comm]
  obtain ⟨E,hE,_⟩ := exists_normalization_iso_of_source_iso (genericMap a) (genericMap b) α compatible
  exact ⟨E,hE⟩

/-- Finiteness and étaleness of a Kummer normalization therefore depend
only on the meromorphic square class. -/
theorem finite_etale_iff_of_square_factor {X : Scheme.{0}} [IsIntegral X]
    (a b : X.functionField) (h : X.functionFieldˣ) (hab : a = h.val^2*b) :
    (IsFinite (genericMap a).fromNormalization ∧ Etale (genericMap a).fromNormalization) ↔
    (IsFinite (genericMap b).fromNormalization ∧ Etale (genericMap b).fromNormalization) := by
  obtain ⟨e,he⟩ := normalization_iso_of_square_factor a b h hab
  have back : e.inv ≫ (genericMap a).fromNormalization = (genericMap b).fromNormalization := by
    rw [← he, e.inv_hom_id_assoc]
  constructor
  · rintro ⟨hf, ht⟩
    rw [← back]
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hf, ht⟩
    rw [← he]
    exact ⟨inferInstance, inferInstance⟩

end OggCES.DyadicCover

