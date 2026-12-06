import OggCES.ProjectiveLineGluing

/-! Properness of the normalized Fourier model over its specified constant
field, via its finite map to the binary projective line. -/

section
noncomputable section

namespace OggCES.J0.BinaryProj

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization NormalizedCharts
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type) [CommRing k]

def constantsEquiv : k ≃+* (Gr k 0) :=
  RingEquiv.ofBijective (algebraMap k (Gr k 0)) ⟨fun _ _ h ↦ MvPolynomial.C_injective (Fin 2) k (congrArg Subtype.val h),by
    intro p
    use p.val.coeff 0
    apply Subtype.ext
    change MvPolynomial.C _ = p.val
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := Fin 2) (R := k)).mpr p.property)).symm⟩

def projToConstants : space k ⟶ Spec (.of k) :=
  Proj.toSpecZero (Gr k) ≫ (Scheme.Spec.mapIso (constantsEquiv k).toCommRingCatIso.op).hom

instance : IsProper (projToConstants k) := by
  let : IsScalarTower k (Gr k 0) (P k) := IsScalarTower.of_algebraMap_eq (R := k) (S := ↑(Gr k 0)) (A := P k) fun c ↦ by rfl
  let : Algebra.FiniteType (Gr k 0) (P k) := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  unfold projToConstants
  infer_instance

variable {F : Type} [Field F] [Algebra k F]

theorem toProj_toConstants (a : F) (h : Transcendental k a) (e : Equiv.Perm (Fin 2)) :
    toProj k a h e ≫ projToConstants k = constantProjection k (line k a) := by
  unfold toProj projToConstants
  rw [Category.assoc, ← Category.assoc (Proj.awayι ..), Proj.awayι_toSpecZero]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  erw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  change (chartEquiv k a h e (fromZeroRingHom _ _ (constantsEquiv k c))).val = algebraMap k F c
  have eqn : fromZeroRingHom (Gr k) (Submonoid.powers (variableAt k (e.symm 1))) (constantsEquiv k c) =
      Away.mk (Gr k) (variable_deg k _) 0 (MvPolynomial.C c)
        (by simp) := by
    apply val_injective (Submonoid.powers _)
    rfl
  rw [eqn, coordinate_eval]
  simp

variable [Nontrivial k]

private theorem _root_.Transcendental.ne_zero {R A : Type*} [CommRing R] [Field A] [Algebra R A]
    [Nontrivial R] {a : A} (h : Transcendental R a) : a ≠ 0 :=
  fun e ↦ h (e ▸ isAlgebraic_zero)

theorem lineIsoProj_left (a : F) (h : Transcendental k a) :
    pushout.inl (lineOpen k a h.ne_zero) (inverseLineOpen k a h.ne_zero) ≫ (lineIsoProj k a h).hom =
      toProj k a h (Equiv.refl _) := pushout.inl_desc _ _ _

theorem lineIsoProj_right (a : F) (h : Transcendental k a) :
    pushout.inr (lineOpen k a h.ne_zero) (inverseLineOpen k a h.ne_zero) ≫ (lineIsoProj k a h).hom =
      toProj k a⁻¹ (fun t ↦ h (IsAlgebraic.inv_iff.mp t)) interchange := pushout.inr_desc _ _ _

section Model
variable (L : Type) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

def modelToProj : model L N hN ⟶ space L :=
  projection L (parameter L N hN) (parameter_ne_zero L N hN) ≫
    (lineIsoProj L _ (parameter_transcendental L N hN)).hom

set_option backward.isDefEq.respectTransparency.types false in
theorem modelToProj_finite : IsFinite (modelToProj L N hN) := by
  exact MorphismProperty.comp_mem (@IsFinite) _ _ (model_projection_finite L N hN)
    (MorphismProperty.of_isIso (@IsFinite) (lineIsoProj L _ (parameter_transcendental L N hN)).hom)

set_option maxHeartbeats 1400000 in
theorem modelToProj_toConstants : modelToProj L N hN ≫ projToConstants L = modelToConstants L N hN := by
  let a := parameter L N hN
  let h := parameter_transcendental L N hN
  apply pushout.hom_ext
  · change firstOpen L a h.ne_zero ≫ (projection L a h.ne_zero ≫ (lineIsoProj L a h).hom) ≫ projToConstants L =
      colimit.ι (chartDiagram L N hN) WalkingSpan.left ≫ colimit.desc _ (constantCocone L N hN)
    erw [Category.assoc, reassoc_of% (projection_first L a h.ne_zero), Category.assoc (mapLine L a),
      ← Category.assoc (pushout.inl (lineOpen L a h.ne_zero) (inverseLineOpen L a h.ne_zero)) (lineIsoProj L a h).hom, lineIsoProj_left L a h,
      toProj_toConstants L a h (Equiv.refl _), colimit.ι_desc]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    erw [← Spec.map_comp]
    rfl
  · change secondOpen L a h.ne_zero ≫ (projection L a h.ne_zero ≫ (lineIsoProj L a h).hom) ≫ projToConstants L =
      colimit.ι (chartDiagram L N hN) WalkingSpan.right ≫ colimit.desc _ (constantCocone L N hN)
    erw [Category.assoc, reassoc_of% (projection_second L a h.ne_zero), Category.assoc (mapLine L a⁻¹),
      ← Category.assoc (pushout.inr (lineOpen L a h.ne_zero) (inverseLineOpen L a h.ne_zero)) (lineIsoProj L a h).hom, lineIsoProj_right L a h,
      toProj_toConstants L a⁻¹ (fun t ↦ h (IsAlgebraic.inv_iff.mp t)) interchange, colimit.ι_desc]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    erw [← Spec.map_comp]
    rfl

/-- The complete normalized Fourier model is proper over its field of
constants at every positive level. -/
theorem model_proper : IsProper (modelToConstants L N hN) := by
  rw [← modelToProj_toConstants]
  let := modelToProj_finite L N hN
  infer_instance

end Model
end OggCES.J0.BinaryProj
