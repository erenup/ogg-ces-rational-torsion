import OggCES.DyadicCurveNormalization
import OggCES.GeometricGenericFibreMap

/-! # Dyadic square charts under a pullback of integral schemes -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace OggCES.GenericFibre
namespace OggCES.DyadicCover
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- Every point admits an affine chart with the local étale Kummer equation. -/
def HasLocalSquareCharts (g : X.functionField) : Prop :=
  ∀ x : X, ∃ W : X.affineOpens, x ∈ (W : X.Opens) ∧ HasSquareChart g W

/-- The chart equations identify the normalization on an entire normal
integral scheme of characteristic-zero function field. -/
theorem HasLocalSquareCharts.finite_etale [CharZero X.functionField]
    {g : X.functionField} (charts : HasLocalSquareCharts g)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsFinite (genericMap g).fromNormalization ∧ Etale (genericMap g).fromNormalization := by
  choose W hx hW using charts
  apply finite_etale_normalization normal g W _ hW
  exact top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hx x⟩)

/-- Dividing the radicand by a meromorphic square preserves all its local
chart equations, including on an open meeting the divisor of that square. -/
theorem HasLocalSquareCharts.of_square_factor {g k : X.functionField}
    (charts : HasLocalSquareCharts g) (t : X.functionFieldˣ) (factor : g = t.val^2 * k) :
    HasLocalSquareCharts k := by
  intro x
  obtain ⟨W,hx,η,h,hn,w,unit,eqn⟩ := charts x
  refine ⟨W,hx,η,h/t.val,div_ne_zero hn t.ne_zero,w,unit,?_⟩
  rw [factor] at eqn
  field_simp [t.ne_zero] at *
  linear_combination eqn

set_option backward.isDefEq.respectTransparency.types false in
/-- An affine morphism taking generic point to generic point carries the
same square charts to the pulled-back rational function. -/
theorem HasLocalSquareCharts.rationalPullback {g : X.functionField} (charts : HasLocalSquareCharts g)
    (f : Y ⟶ X) [IsAffineHom f] (hf : f (genericPoint Y) = genericPoint X) :
    HasLocalSquareCharts ((OggCES.GenericFibre.rationalPullback f hf).hom g) := by
  intro y
  obtain ⟨U,hx,η,h,hn,w,unit,eqn⟩ := charts (f y)
  let V : Y.affineOpens := ⟨f ⁻¹ᵁ (U : X.Opens),U.2.preimage f⟩
  have ν : genericPoint Y ∈ (V : Y.Opens) := show f (genericPoint Y) ∈ (U : X.Opens) from hf ▸ η
  let j := (OggCES.GenericFibre.rationalPullback f hf).hom
  let ψ := (f.app (U : X.Opens)).hom
  have mapW : IsUnit (1+4*ψ w) := by simpa only [map_add,map_one,map_mul,map_ofNat] using unit.map ψ
  refine ⟨V,hx,ν,j h,(map_ne_zero j).mpr hn,ψ w,mapW,?_⟩
  change j g = _
  rw [eqn,map_mul,map_pow]
  congr 1
  have e := ConcreteCategory.congr_hom (germ_rationalPullback f hf (U : X.Opens) η) (1+4*w)
  simpa only [CommRingCat.comp_apply,map_add,map_one,map_mul,map_ofNat] using e

end OggCES.DyadicCover

