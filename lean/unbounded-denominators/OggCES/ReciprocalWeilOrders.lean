module
public import OggCES.BoundaryWeilPlaces
public import OggCES.GenericChartCompatibility

/-! Intrinsic generic functions and orders in both charts use the same
embedding of their integral closures into the Fourier field. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NormalizedCharts GlobalTate

set_option backward.isDefEq.respectTransparency false
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field k N hn
local notation "a" => parameter k N hn
local notation "ha" => Transcendental.ne_zero (parameter_transcendental k N hn)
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

theorem reciprocal_generic_equiv (x : (C).functionField) :
    affineGenericField (.of S) j₂ K x = modelFunctionField k N hn x := by
  let f : CommRingCat.of R ⟶ .of T := CommRingCat.ofHom (Subalgebra.inclusion (finite_le_intersection k N hn)).toRingHom
  let g : CommRingCat.of S ⟶ .of T := CommRingCat.ofHom (Subalgebra.inclusion (reciprocal_le_intersection k N hn)).toRingHom
  let e := specIso (affineRing k N hn) (normalizedLine k a) (finiteChartEquiv k N hn)
  let l := overlapOpen k a ha
  let r := reciprocalOpen k a ha
  have hf : Spec.map f = l ≫ e.inv := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    erw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  have hg : Spec.map g = r := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    erw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  let : IsOpenImmersion (Spec.map f) := hf ▸ IsOpenImmersion.comp l e.inv
  let : IsOpenImmersion (Spec.map g) := hg ▸ inferInstanceAs (IsOpenImmersion r)
  have mix : Spec.map g ≫ j₂ = Spec.map f ≫ affineOpen k N hn := by
    rw [hf,hg]
    change r ≫ pushout.inr l r = (l ≫ e.inv) ≫ e.hom ≫ pushout.inl l r
    rw [Category.assoc,e.inv_hom_id_assoc]
    exact pushout.condition.symm
  have left := affineFunctionEquiv_refine (.of S) (.of T) j₂ g K (fun _ ↦ rfl) x
  have right := affineFunctionEquiv_refine (.of R) (.of T) (affineOpen k N hn) f K (fun _ ↦ rfl) x
  have eh : affineGenericField (.of T) (Spec.map g ≫ j₂) K x =
      affineGenericField (.of T) (Spec.map f ≫ affineOpen k N hn) K x := by
    congr 2
  exact left.symm.trans (eh.trans right)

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
