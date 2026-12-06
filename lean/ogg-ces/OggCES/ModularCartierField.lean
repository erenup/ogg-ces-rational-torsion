import OggCES.LineFramePullback
import OggCES.CompactPointPullback
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The generic-stalk map of the genuine change-of-constants morphism
is the prescribed inclusion of modular Fourier function fields. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CompactWeil CompactChart NormalizedCharts GlobalTate FourierGalois
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

theorem genericHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f (genericPoint X) = genericPoint Y)
    (hg : g (genericPoint Y) = genericPoint Z) (a : Z.functionField) :
    genericHom (f ≫ g) ((congrArg g hf).trans hg) a = genericHom f hf (genericHom g hg a) := by
  let p := genericPoint X
  obtain ⟨b,rfl⟩ := generic_stalk_map_surjective (X:=Z) (p:=g (f p)) ((congrArg g hf).trans hg) a
  rw [genericHom_stalk g hg (f p),genericHom_stalk f hf p]
  refine (genericHom_stalk (f ≫ g) _ p b).trans ?_
  exact congrArg (fun t : Z.presheaf.stalk (g (f p)) ⟶ X.presheaf.stalk p ↦
    (X.presheaf.stalkSpecializes (genericPoint_specializes p)).hom (t.hom b)) (Scheme.Hom.stalkMap_comp f g p)

theorem genericHom_spec (R T : CommRingCat.{0}) [IsDomain R] [IsDomain T] (φ : R ⟶ T)
    (h : (Spec.map φ) (genericPoint (Spec T)) = genericPoint (Spec R)) (r : R) :
    genericHom (Spec.map φ) h (algebraMap R (Spec R).functionField r) =
      algebraMap T (Spec T).functionField (φ.hom r) := by
  let p := genericPoint (Spec T)
  have atp (A : CommRingCat.{0}) [IsDomain A] (x : Spec A) (a : A) :
      algebraMap ((Spec A).presheaf.stalk x) (Spec A).functionField (StructureSheaf.toStalk A x a) =
        algebraMap A (Spec A).functionField a := by
    change (StructureSheaf.toStalk A x ≫ (Spec A).presheaf.stalkSpecializes (genericPoint_specializes x)).hom a = _
    dsimp only [StructureSheaf.toStalk]
    erw [Category.assoc,(structurePresheafInCommRingCat A).germ_stalkSpecializes]
    rfl
  rw [← atp R (Spec.map φ p) r,genericHom_stalk _ h p,← atp T p (φ.hom r)]
  refine congrArg ((Spec T).presheaf.stalkSpecializes (genericPoint_specializes p)).hom ?_
  exact congrArg (fun t : R ⟶ (Spec T).presheaf.stalk p ↦ t.hom r) (stalkMap_toStalk φ p)

theorem generic_of_surjective (f : X ⟶ Y) [Surjective f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ,f.surjective.range_eq,closure_univ] at h
  exact h.eq (genericPoint_spec Y)

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N≠0)
local instance constantsAlg (c : Type) [Field c] [CharZero c] : Algebra c (field c N hn) :=
  (field c N hn).toSubalgebra.algebra
local notation "π" => modelToRational k N hn
local notation "C" => model ℚ N hn
local notation "D" => model k N hn
local notation "E" => field k N hn
local notation "K" => field ℚ N hn

theorem model_generic : π (genericPoint D) = genericPoint C := by
  let : Surjective π := MorphismProperty.of_isPullback (P:=@Surjective) (model_scalar_square k N hn).flip inferInstance
  exact generic_of_surjective π

private theorem genericHom_congr {a b : X ⟶ Y} (e : a = b) (ha hb) :
    genericHom a ha = genericHom b hb := by subst b; rfl

private theorem square_generic {W : Scheme.{0}} [IsIntegral W] (f : X ⟶ Y) (g : Y ⟶ W)
    (a : X ⟶ Z) (b : Z ⟶ W) (comm : f ≫ g = a ≫ b)
    (hf : f (genericPoint X) = genericPoint Y) (hg : g (genericPoint Y) = genericPoint W)
    (ha : a (genericPoint X) = genericPoint Z) (hb : b (genericPoint Z) = genericPoint W)
    (u : W.functionField) : genericHom f hf (genericHom g hg u) = genericHom a ha (genericHom b hb u) := by
  rw [← genericHom_comp,← genericHom_comp]
  exact RingHom.congr_fun (genericHom_congr comm _ _) u

attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.finiteField
  GlobalTate.scalarTower GlobalTate.separable PlaneNormalization.baseTower

set_option maxHeartbeats 2000000 in
theorem model_generic_fourier (u : (C).functionField) :
    modelFunctionField k N hn (genericHom π (model_generic k N hn) u) =
      rationalInclusion k N hn (modelFunctionField ℚ N hn u) := by
  let R : CommRingCat := .of (affineRing ℚ N hn)
  let T : CommRingCat := .of (affineRing k N hn)
  let : IsDomain R := inferInstanceAs (IsDomain (ring false ℚ N hn))
  let : IsDomain T := inferInstanceAs (IsDomain (ring false k N hn))
  let φ : R ⟶ T := CommRingCat.ofHom (algebraMap (ring false ℚ N hn) (ring false k N hn))
  let i := chart false k N hn
  let j := chart false ℚ N hn
  let : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (affineOpen k N hn))
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (affineOpen ℚ N hn))
  have hf : (Spec.map φ) (genericPoint (Spec T)) = genericPoint (Spec R) := by
    apply PrimeSpectrum.ext
    rw [genericPoint_eq_bot_of_affine,genericPoint_eq_bot_of_affine]
    change RingHom.ker φ.hom = ⊥
    apply (RingHom.ker_eq_bot_iff_eq_zero φ.hom).mpr
    intro r hr
    exact TensorChartPlaces.inclusion_injective k _ _ (scalar false k N hn) (hr.trans (map_zero φ.hom).symm)
  have eq := square_generic i π (Spec.map φ) j (natural_chart false k N hn)
    (genericPoint_eq_of_isOpenImmersion i) (model_generic k N hn) hf (genericPoint_eq_of_isOpenImmersion j) u
  let : Algebra R K := (affineRing ℚ N hn).toSubring.subtype.toAlgebra
  let : Algebra T E := (affineRing k N hn).toSubring.subtype.toAlgebra
  let : Algebra R (Spec R).functionField := instAlgebraCarrierFunctionFieldSpec R
  let : Algebra T (Spec T).functionField := instAlgebraCarrierFunctionFieldSpec T
  let : IsFractionRing R (Spec R).functionField := functionField_isFractionRing_of_affine R
  let : IsFractionRing T (Spec T).functionField := functionField_isFractionRing_of_affine T
  let : IsFractionRing R K := FunctionField.ringOfIntegers.instIsFractionRingSubtypeMemSubalgebraPolynomial ℚ K
  let : IsFractionRing T E := FunctionField.ringOfIntegers.instIsFractionRingSubtypeMemSubalgebraPolynomial k E
  let A := IsLocalization.algEquiv (nonZeroDivisors R) (Spec R).functionField K
  let B := IsLocalization.algEquiv (nonZeroDivisors T) (Spec T).functionField E
  have same : B.toRingHom.comp (genericHom (Spec.map φ) hf) = (rationalInclusion k N hn).comp A.toRingHom := by
    apply IsFractionRing.ringHom_ext (A:=R)
    intro r
    change B (genericHom (Spec.map φ) hf (algebraMap R _ r)) = rationalInclusion k N hn (A (algebraMap R _ r))
    rw [genericHom_spec,B.commutes,A.commutes]
    exact inclusion_field false k N hn r
  change B (genericHom i (genericPoint_eq_of_isOpenImmersion i) (genericHom π (model_generic k N hn) u)) =
    rationalInclusion k N hn (A (genericHom j (genericPoint_eq_of_isOpenImmersion j) u))
  rw [eq]
  exact RingHom.congr_fun same _

end OggCES.J0.CurveCartier
