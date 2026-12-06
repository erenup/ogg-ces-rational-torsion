import OggCES.BoundaryWeilPlaces
import OggCES.GenericChartCompatibility

/-! Intrinsic generic functions and orders in both charts use the same
embedding of their integral closures into the Fourier field. -/

section
noncomputable section
namespace OggCES.J0.CompactWeil
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NormalizedCharts GlobalTate

set_option backward.isDefEq.respectTransparency false
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field k N hn
local notation "a" => parameter k N hn
local notation "ha" => parameter_ne_zero k N hn
local notation "R" => affineRing k N hn
local notation "S" => reciprocalChart k N hn
local notation "T" => intersectionChart k N hn
local notation "C" => model k N hn
local notation "j₂" => inverseOpen k N hn
local instance : Algebra k K := (field k N hn).toSubalgebra.algebra

theorem reciprocal_fraction_all : IsFractionRing S K := by
  let : IsFractionRing (normalizedLine k a) K :=
    IsFractionRing.of_ringEquiv_left (finiteChartEquiv k N hn).symm (fun _ ↦ rfl)
  exact reciprocal_fractionField k _ ha

theorem shared_fraction : IsFractionRing T K := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨b,c,_,hx⟩ := IsFractionRing.div_surjective R x
  exact ⟨⟨b.val,finite_le_intersection k N hn b.property⟩,
    ⟨c.val,finite_le_intersection k N hn c.property⟩,hx.symm⟩

attribute [local instance] reciprocal_fraction_all shared_fraction

private theorem generic_congr {X : Scheme.{0}} [IsIntegral X] (overlapRing : CommRingCat.{0})
    [IsDomain overlapRing] {u v : Spec overlapRing ⟶ X} [IsOpenImmersion u] [IsOpenImmersion v]
    (targetField : Type) [Field targetField] [Algebra overlapRing targetField] [IsFractionRing overlapRing targetField] (h : u = v) (x : X.functionField) :
    affineGenericField overlapRing u targetField x = affineGenericField overlapRing v targetField x := by
  subst v
  rfl

private theorem compare_charts {X : Scheme.{0}} [IsIntegral X] (firstRing secondRing overlapRing : CommRingCat.{0})
    [IsDomain firstRing] [IsDomain secondRing] [IsDomain overlapRing]
    (i : Spec firstRing ⟶ X) (j : Spec secondRing ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    (f : firstRing ⟶ overlapRing) (g : secondRing ⟶ overlapRing) [IsOpenImmersion (Spec.map f)] [IsOpenImmersion (Spec.map g)]
    (targetField : Type) [Field targetField] [Algebra firstRing targetField] [Algebra secondRing targetField] [Algebra overlapRing targetField]
    [IsFractionRing firstRing targetField] [IsFractionRing secondRing targetField] [IsFractionRing overlapRing targetField]
    (hf : ∀ r : firstRing, algebraMap overlapRing targetField (f.hom r) = algebraMap firstRing targetField r)
    (hg : ∀ s : secondRing, algebraMap overlapRing targetField (g.hom s) = algebraMap secondRing targetField s)
    (mix : Spec.map g ≫ j = Spec.map f ≫ i) (x : X.functionField) :
    affineGenericField secondRing j targetField x = affineGenericField firstRing i targetField x :=
  (affineFunctionEquiv_refine secondRing overlapRing j g targetField hg x).symm.trans
    ((generic_congr overlapRing targetField mix x).trans (affineFunctionEquiv_refine firstRing overlapRing i f targetField hf x))

private theorem chart_map_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (i : A →+* B) (j : B →+* D) :
    Spec.map (CommRingCat.ofHom (j.comp i)) =
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom i) := by
  rw [← Spec.map_comp]
  rfl

private theorem after_chart_iso {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (e : A ≃+* B) (j : B →+* D) :
    Spec.map (CommRingCat.ofHom (j.comp e.toRingHom)) =
      Spec.map (CommRingCat.ofHom j) ≫ (specIso A B e).inv :=
  chart_map_comp e.toRingHom j

private theorem before_chart_iso {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (i : A →+* B) (e : B ≃+* D) :
    Spec.map (CommRingCat.ofHom (e.toRingHom.comp i)) =
      (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom ≫ Spec.map (CommRingCat.ofHom i) :=
  chart_map_comp i e.toRingHom

private theorem restricted_scalar_val {baseA baseB F : Type} [CommRing baseA] [CommRing baseB]
    [Field F] [Algebra baseA F] [Algebra baseB F]
    (src : Subalgebra baseA F) (dst : Subalgebra baseB F)
    (incl : ∀ x : src, x.val ∈ dst) (x : src) :
    let alg := (src.toSubring.subtype.codRestrict dst incl).toAlgebra
    (@algebraMap src dst _ _ alg x).val = x.val := rfl

omit [CharZero k] in
private theorem overlap_scalar_val {F : Type} [Field F] [Algebra k F] (z : F)
    (x : normalizedLine k z) :
    (@algebraMap (normalizedLine k z) (normalizedTorus k z) _ _ (normalizedAlgebra k z) x).val = x.val := by
  let _ := lineToTorus k z
  let _ := torusTower k z
  exact restricted_scalar_val (normalizedLine k z) (normalizedTorus k z) (fun t ↦ t.property.tower_top) x

omit [CharZero k] in
private theorem torus_val {F : Type} [Field F] [Algebra k F] (z : F) (x : normalizedTorus k z⁻¹) :
    (reciprocalTorusEquiv k z x).val = x.val :=
  RingEquiv.coe_subringCongr_apply (s := (normalizedTorus k z⁻¹).toSubring)
    (t := (normalizedTorus k z).toSubring) _ x

private theorem finite_equiv_val (x : R) : (finiteChartEquiv k N hn x).val = x.val :=
  RingEquiv.coe_subringCongr_apply (s := (affineRing k N hn).toSubring)
    (t := (normalizedLine k a).toSubring) _ x

omit [CharZero k] in
set_option maxHeartbeats 500000 in
private theorem shared_chart_field {F : Type} [Field F] [Algebra k F] (z : F) (nz : z ≠ 0)
    (A : CommRingCat.{0}) [IsDomain A] [Algebra A F] [IsFractionRing A F]
    [IsFractionRing (normalizedLine k z⁻¹) F] [IsFractionRing (normalizedTorus k z) F]
    [IsIntegral (glued k z nz)] (e : A ≃+* normalizedLine k z)
    (ec : ∀ y : A, (e y).val = algebraMap A F y) (x : (glued k z nz).functionField) :
    affineGenericField (.of (normalizedLine k z⁻¹)) (secondOpen k z nz) F x =
      affineGenericField A ((specIso A (normalizedLine k z) e).hom ≫ firstOpen k z nz) F x := by
  let q := (@algebraMap (normalizedLine k z) (normalizedTorus k z) _ _ (normalizedAlgebra k z))
  let q' := (@algebraMap (normalizedLine k z⁻¹) (normalizedTorus k z⁻¹) _ _ (normalizedAlgebra k z⁻¹))
  let s := reciprocalTorusEquiv k z
  let f : A ⟶ .of (normalizedTorus k z) := CommRingCat.ofHom (q.comp e.toRingHom)
  let g : CommRingCat.of (normalizedLine k z⁻¹) ⟶ .of (normalizedTorus k z) :=
    CommRingCat.ofHom (s.toRingHom.comp q')
  let j := specIso A (normalizedLine k z) e
  let l := overlapOpen k z nz
  let r := reciprocalOpen k z nz
  have hf : Spec.map f = l ≫ j.inv := after_chart_iso e q
  have hg : Spec.map g = r := before_chart_iso q' s
  let _ : IsOpenImmersion (Spec.map f) := hf ▸ IsOpenImmersion.comp l j.inv
  let _ : IsOpenImmersion (Spec.map g) := hg ▸ inferInstanceAs (IsOpenImmersion r)
  have mix : Spec.map g ≫ secondOpen k z nz = Spec.map f ≫ j.hom ≫ firstOpen k z nz := by
    rw [hf, hg]
    change r ≫ pushout.inr l r = (l ≫ j.inv) ≫ j.hom ≫ pushout.inl l r
    rw [Category.assoc, j.inv_hom_id_assoc]
    exact pushout.condition.symm
  exact compare_charts A (.of (normalizedLine k z⁻¹)) (.of (normalizedTorus k z))
    (j.hom ≫ firstOpen k z nz) (secondOpen k z nz) f g F
    (fun y ↦ (overlap_scalar_val k z (e y)).trans (ec y))
    (fun y ↦ (torus_val k z (q' y)).trans (overlap_scalar_val k z⁻¹ y)) mix x

theorem reciprocal_generic_equiv (x : (C).functionField) :
    affineGenericField (.of S) j₂ K x = modelFunctionField k N hn x := by
  let _ : IsFractionRing (normalizedLine k a⁻¹) K := reciprocal_fraction_all k N hn
  let _ : IsFractionRing (normalizedTorus k a) K := shared_fraction k N hn
  let _ : IsIntegral (glued k a ha) := model_integral k N hn
  exact shared_chart_field k a ha (.of R) (finiteChartEquiv k N hn) (finite_equiv_val k N hn) x

local instance : IsDedekindDomain S := chart_dedekind k N hn _ fun h ↦ parameter_transcendental k N hn (IsAlgebraic.inv_iff.mp h)

theorem reciprocal_principal (u : Additive (C).functionFieldˣ) (v : HeightOneSpectrum S) :
    principal k N hn u (inversePoint k N hn v) =
      -WithZero.log (v.valuation K (modelFunctionField k N hn u.toMul.val)) := by
  let p := inversePoint k N hn v
  let := closed_stalk_dvr k N hn p
  change WithZero.log (Ring.ordFrac ((C).presheaf.stalk p.val) u.toMul.val) = _
  let ax := affineGenericField (.of S) j₂ K
  have h : Ring.ordFrac ((C).presheaf.stalk p.val) u.toMul.val = (v.valuation K (ax u.toMul.val))⁻¹ :=
    order_on_affine (.of S) j₂ K v u.toMul.val
  rw [h,WithZero.log_inv,show ax u.toMul.val = _ from reciprocal_generic_equiv k N hn _]

end OggCES.J0.CompactWeil
