module

public import OggCES.ProjectiveLineCoordinates
public import OggCES.FiniteModelMorphism
public import OggCES.GluedModelBaseChange
public import OggCES.TwoOpenPushout
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The glued j-line is the projective spectrum of the binary polynomial
ring. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.BinaryProj

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization NormalizedCharts
open scoped Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type) [CommRing k] {F : Type} [Field F] [Algebra k F]
abbrev interchange : Equiv.Perm (Fin 2) := Equiv.swap 0 1
abbrev space := Proj (Gr k)

def chartEquiv (a : F) (h : Transcendental k a) (e : Equiv.Perm (Fin 2)) :
    chart k (e.symm 1) ≃+* line k a :=
  (polynomialChart k e).trans (Polynomial.algEquivOfTranscendental k a h).toRingEquiv

theorem coordinate_eval (a : F) (h : Transcendental k a) (e : Equiv.Perm (Fin 2)) (n : ℕ)
    (p : P k) (hp : p ∈ Gr k (n • 1)) :
    (chartEquiv k a h e (Away.mk (Gr k) (variable_deg k _) n p hp)).val =
      MvPolynomial.aeval (fun i ↦ ![a,1] (e i)) p := by
  let g := (Polynomial.algEquivOfTranscendental k a h).toAlgHom
  let f := (((line k a).val.comp g).comp (MvPolynomial.aeval ![Polynomial.X,1])).comp
    (MvPolynomial.renameEquiv k e).toAlgHom
  have : f = MvPolynomial.aeval (fun i ↦ ![a,1] (e i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change (g (MvPolynomial.aeval ![Polynomial.X,1] (MvPolynomial.rename e (MvPolynomial.X i)))).val = _
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    generalize e i = u
    fin_cases u
    · change ((Polynomial.algEquivOfTranscendental k a h) Polynomial.X).val = a
      rw [Polynomial.algEquivOfTranscendental_apply_X]
    · change (line k a).val (g 1) = 1
      simp
  change (g (dehomChart k e _)).val = _
  rw [dehomChart_mk]
  exact DFunLike.congr_fun this p

def toProj (a : F) (h : Transcendental k a) (e : Equiv.Perm (Fin 2)) :
    Spec (.of (line k a)) ⟶ space k :=
  (Scheme.Spec.mapIso (chartEquiv k a h e).toCommRingCatIso.op).hom ≫
    Proj.awayι (Gr k) _ (variable_deg k (e.symm 1)) one_pos

instance (a : F) (h : Transcendental k a) (e : Equiv.Perm (Fin 2)) :
    IsOpenImmersion (toProj k a h e) := by unfold toProj; infer_instance

theorem toProj_range (a : F) (h : Transcendental k a) (e : Equiv.Perm (Fin 2)) :
    (toProj k a h e).opensRange = Proj.basicOpen (Gr k) (variableAt k (e.symm 1)) :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι ..)

def torusParam (a : F) : torus k a := ⟨a,Algebra.subset_adjoin (by simp)⟩
def torusInv (a : F) : torus k a := ⟨a⁻¹,Algebra.subset_adjoin (by simp)⟩

abbrev productVar : P k := variableAt k 1 * variableAt k 0
theorem product_deg : productVar k ∈ Gr k (1+1) := SetLike.mul_mem_graded (variable_deg k 1) (variable_deg k 0)

def overlapEvaluate (a : F) (ha : a ≠ 0) : Away (Gr k) (productVar k) →+* torus k a :=
  let f := (MvPolynomial.aeval (R := k) ![torusParam k a,1]).toRingHom
  let h : f (productVar k) * torusInv k a = 1 := by
    change MvPolynomial.aeval _ (_ * _) * _ = _
    simp only [map_mul, variableAt, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    exact Subtype.ext (mul_inv_cancel₀ ha)
  (Localization.awayLift f _ (isUnit_iff_exists_inv.mpr ⟨_,h⟩)).comp (algebraMap _ _)

theorem overlapEvaluate_mk (a : F) (ha : a ≠ 0) (n : ℕ) (p : P k) (hp : p ∈ Gr k (n • (1+1))) :
    (overlapEvaluate k a ha (Away.mk (Gr k) (product_deg k) n p hp)).val =
      MvPolynomial.aeval ![a,1] p * (a⁻¹)^n := by
  let f := (MvPolynomial.aeval (R := k) ![torusParam k a,1]).toRingHom
  have hu : f (productVar k) * torusInv k a = 1 := by
    change MvPolynomial.aeval _ (_ * _) * _ = _
    simp only [map_mul, variableAt, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    exact Subtype.ext (mul_inv_cancel₀ ha)
  change (Localization.awayLift f _ (isUnit_iff_exists_inv.mpr ⟨_,hu⟩) (Localization.mk p _)).val = _
  rw [Localization.awayLift_mk (hv := hu)]
  change (torus k a).val (MvPolynomial.aeval ![torusParam k a,1] p) * _ = _
  congr 1
  have eqn : (torus k a).val.comp (MvPolynomial.aeval ![torusParam k a,1]) = MvPolynomial.aeval ![a,1] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [torusParam]
  exact DFunLike.congr_fun eqn p

private theorem scale_evaluation (a : F) (ha : a ≠ 0) (p : P k) (n : ℕ) (hp : p.IsHomogeneous n) :
    MvPolynomial.aeval ![1,a⁻¹] p = MvPolynomial.aeval ![a,1] p * (a⁻¹)^n := by
  have eqn : (![1,a⁻¹] : Fin 2 → F) = a⁻¹ • ![a,1] := by
    funext i
    fin_cases i <;> simp [ha]
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rw [eqn, (hp.map (algebraMap k F)).eval_smul]
  exact mul_comm _ _

def toProjOverlap (a : F) (ha : a ≠ 0) : Spec (.of (torus k a)) ⟶ space k :=
  Spec.map (CommRingCat.ofHom (overlapEvaluate k a ha)) ≫ Proj.awayι (Gr k) _ (product_deg k) (by decide)

variable [Nontrivial k]

private theorem left_overlap (a : F) (h : Transcendental k a) :
    lineOpen k a h.ne_zero ≫ toProj k a h (Equiv.refl _) = toProjOverlap k a h.ne_zero := by
  unfold toProj toProjOverlap
  rw [← Proj.SpecMap_awayMap_awayι (Gr k) (variable_deg k 1) one_pos (variable_deg k 0) rfl, ← Category.assoc, ← Category.assoc]
  congr 1
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  erw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (Gr k) (variable_deg k 1) z
  apply Subtype.ext
  change (chartEquiv k a h (Equiv.refl _) _).val = (overlapEvaluate k a h.ne_zero (awayMap (Gr k) (variable_deg k 0) rfl _)).val
  erw [coordinate_eval, awayMap_mk, overlapEvaluate_mk]
  simp [variableAt, h.ne_zero]

set_option maxHeartbeats 1000000 in
private theorem right_overlap (a : F) (h : Transcendental k a) :
    let hi : Transcendental k a⁻¹ := fun t ↦ h (IsAlgebraic.inv_iff.mp t)
    inverseLineOpen k a h.ne_zero ≫ toProj k a⁻¹ hi interchange = toProjOverlap k a h.ne_zero := by
  dsimp only
  let hi : Transcendental k a⁻¹ := fun t ↦ h (IsAlgebraic.inv_iff.mp t)
  unfold toProj toProjOverlap
  rw [← Proj.SpecMap_awayMap_awayι (Gr k) (variable_deg k 0) one_pos (variable_deg k 1) (mul_comm _ _), ← Category.assoc, ← Category.assoc]
  congr 1
  unfold inverseLineOpen
  change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  erw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (Gr k) (variable_deg k 0) z
  apply Subtype.ext
  change (chartEquiv k a⁻¹ hi interchange _).val = (overlapEvaluate k a h.ne_zero (awayMap (Gr k) (variable_deg k 1) (mul_comm _ _) _)).val
  erw [coordinate_eval, awayMap_mk, overlapEvaluate_mk]
  have eqn : (fun i ↦ (![a⁻¹,1] : Fin 2 → F) (interchange i)) = ![1,a⁻¹] := by
    funext i
    fin_cases i <;> simp [interchange]
  rw [eqn]
  simpa [variableAt] using scale_evaluation k a h.ne_zero p n (by simpa using hp)

omit [Nontrivial k] in
theorem variable_cover (x : space k) :
    x ∈ Proj.basicOpen (Gr k) (variableAt k 1) ∨ x ∈ Proj.basicOpen (Gr k) (variableAt k 0) := by
  change _ ∉ x.asHomogeneousIdeal ∨ _ ∉ x.asHomogeneousIdeal
  by_contra! hx
  apply x.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le (Gr k)).mpr
  intro n hn p hp
  have hI : MvPolynomial.idealOfVars (Fin 2) k ≤ x.asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hx.2
    · exact hx.1
  apply hI
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 2) k), MvPolynomial.mem_pow_idealOfVars_iff]
  intro d hd
  have hd' := (show p.IsHomogeneous n from hp).degree_eq_sum_deg_support hd
  simpa only [Finsupp.degree_apply, ← hd'] using (Nat.succ_le_of_lt hn)

theorem proj_cartesian (a : F) (h : Transcendental k a) :
    let hi : Transcendental k a⁻¹ := fun t ↦ h (IsAlgebraic.inv_iff.mp t)
    IsPullback (lineOpen k a h.ne_zero) (inverseLineOpen k a h.ne_zero)
      (toProj k a h (Equiv.refl _)) (toProj k a⁻¹ hi interchange) := by
  dsimp only
  let hi : Transcendental k a⁻¹ := fun t ↦ h (IsAlgebraic.inv_iff.mp t)
  have : IsOpenImmersion (toProj k a⁻¹ hi interchange) := by unfold toProj; infer_instance
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · exact (left_overlap k a h).trans (right_overlap k a h).symm
  · erw [toProj_range k a⁻¹ hi interchange]
    change (toProj k a h (Equiv.refl _)) ⁻¹ᵁ Proj.basicOpen (Gr k) (variableAt k 0) = _
    unfold toProj
    erw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (Gr k) (variable_deg k 1) one_pos (variable_deg k 0) one_pos]
    let := lineToTorus k a
    let := torus_away k a h.ne_zero
    have range : (lineOpen k a h.ne_zero).opensRange = PrimeSpectrum.basicOpen (coordinate k a) :=
      TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range (torus k a) _)
    rw [range]
    change PrimeSpectrum.basicOpen (chartEquiv k a h (Equiv.refl _) (Away.isLocalizationElem (variable_deg k 1) (variable_deg k 0))) = _
    apply congrArg PrimeSpectrum.basicOpen
    apply Subtype.ext
    erw [coordinate_eval]
    simp [variableAt, coordinate]

/-- The affine j-line and the reciprocal affine line glue canonically to
the projective spectrum of the homogeneous binary polynomial ring. -/
def lineIsoProj (a : F) (h : Transcendental k a) : baseLine k a h.ne_zero ≅ space k := by
  unfold baseLine
  let hi : Transcendental k a⁻¹ := fun t ↦ h (IsAlgebraic.inv_iff.mp t)
  let u := toProj k a h (Equiv.refl _)
  let v := toProj k a⁻¹ hi interchange
  let p : IsPullback (lineOpen k a h.ne_zero) (inverseLineOpen k a h.ne_zero) u v := proj_cartesian k a h
  letI : IsOpenImmersion u := by unfold u toProj; infer_instance
  letI : IsOpenImmersion v := by unfold v toProj; infer_instance
  have cov (x : space k) : x ∈ Set.range u ∨ x ∈ Set.range v := by
    change x ∈ u.opensRange ∨ x ∈ v.opensRange
    erw [toProj_range k a h (Equiv.refl _), toProj_range k a⁻¹ hi interchange]
    exact variable_cover k x
  exact @asIso _ _ _ _ (pushout.desc u v p.w) (OpenDiagram.twoOpen_isIso _ _ p cov)

end OggCES.J0.BinaryProj
