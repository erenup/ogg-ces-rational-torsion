import OggCES.DyadicModularNormalization
import OggCES.DyadicScalarDescent
import OggCES.DyadicModelSquareCharts
import Definitions.Def_AlgebraicCurve_SemistableModel

/-! # A single scalar twist for compatible square frames on the good modular curve -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OggCES.DyadicPicard OggCES.DyadicCover OggCES.DyadicEtaleChart
open AlgebraicCurve.SemistableModel
namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP
local prefix:max "↧" => CommRingCat.of

abbrev modFourProjection (N : ℕ) [NeZero N] :=
  pullback.fst (igusaTo N 2) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk modFourIdeal)))

/-- Restrict a scalar on the dyadic base to a regular function on an open. -/
def scalarOn (N : ℕ) [NeZero N] (U : (ModularCurve.IgusaScheme N 2).Opens) :
    baseRing 2 →+* Γ(ModularCurve.IgusaScheme N 2,U) :=
  (restrictSection le_top).comp ((igusaTo N 2).appTop.hom.comp (Scheme.ΓSpecIso ↧(baseRing 2)).inv.hom)

set_option backward.isDefEq.respectTransparency.types false in
/-- The restriction of a base scalar commutes with reduction to the actual mod-four fibre. -/
theorem scalarOn_reduces (N : ℕ) [NeZero N] (U : (ModularCurve.IgusaScheme N 2).Opens)
    (r : baseRing 2) :
    ((modFourProjection N).app U).hom (scalarOn N U r) =
      restrictSection (X := modFourCurve N) (le_top : modFourProjection N ⁻¹ᵁ U ≤ ⊤) (modFourScalar N r) := by
  exact OggCES.DyadicCover.baseScalarOn_reduces (igusaTo N 2) (Ideal.Quotient.mk modFourIdeal) U r

set_option backward.isDefEq.respectTransparency.types false in
/-- For odd level, meromorphic square frames whose transition squares have
the prescribed mod-two form admit one base-unit twist with finite étale
normalization. The twist is obtained from the model itself. -/
theorem exists_finite_etale_scalar_twist (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N) :
    let := isIntegral N 2
    let X := ModularCurve.IgusaScheme N 2
    let F := modFourProjection N
    ∀ {ι : Type} (V : ι → X.affineOpens) (_ : (⨆ i, (V i : X.Opens)) = ⊤)
      (η : ∀ i, genericPoint X ∈ (V i : X.Opens)) (g : X.functionField)
      (h : ι → X.functionField) (_ : ∀ i, h i ≠ 0) (u : ∀ i, (Γ(X,(V i : X.Opens)))ˣ),
      (∀ i, g = h i ^ 2 * (X.presheaf.germ _ (genericPoint X) (η i)).hom (u i).val) →
      (∀ i j, ∃ a : Γ(modFourCurve N,(F ⁻¹ᵁ (V i : X.Opens)) ⊓ (F ⁻¹ᵁ (V j : X.Opens))),
        restrictSection (X := modFourCurve N) (inf_le_left (b := F ⁻¹ᵁ (V j : X.Opens)))
          ((F.app (V i : X.Opens)).hom (u i).val) =
          (1+2*a)^2 * restrictSection (X := modFourCurve N) (inf_le_right (a := F ⁻¹ᵁ (V i : X.Opens)))
            ((F.app (V j : X.Opens)).hom (u j).val)) →
      ∃ c : (baseRing 2)ˣ,
        let adjusted := baseToFunctionField (igusaTo N 2) c.val * g
        IsFinite (genericMap adjusted).fromNormalization ∧ Etale (genericMap adjusted).fromNormalization := by
  intro integral X F ι V cover η g h hn u eqn transitions
  let W (i : ι) := F ⁻¹ᵁ (V i : X.Opens)
  let v (i : ι) := Units.map ((F.app (V i : X.Opens)).hom.toMonoidHom) (u i)
  obtain ⟨c, hc⟩ := exists_mod_four_scalar_of_local_square_units N hN W (F.iSup_preimage_eq_top cover) v transitions
  refine ⟨c⁻¹,finite_etale_dyadic_normalization N _ V cover ?_⟩
  intro i
  let U : X.Opens := V i
  let germ := (X.presheaf.germ U (genericPoint X) (η i)).hom
  let d := Units.map (scalarOn N U).toMonoidHom c
  have equal : (F.app U).hom d.val = (F.app U).hom (u i).val :=
    (scalarOn_reduces N U c.val).trans (hc i)
  have same := (eq_mod_of_equal_on_closed_base_change (igusaTo N 2) 4 (V i).2 _ _ equal).symm
  obtain ⟨w, hw⟩ := unit_ratio_of_eq_mod_four d (u i) same
  have inv : germ (d⁻¹ : (Γ(X,U))ˣ).val = baseToFunctionField (igusaTo N 2) (c⁻¹ : (baseRing 2)ˣ).val :=
    X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (genericPoint X) (η i) _
  refine ⟨η i, h i, hn i, w, hw ▸ (d⁻¹ * u i).isUnit, ?_⟩
  change baseToFunctionField (igusaTo N 2) (c⁻¹ : (baseRing 2)ˣ).val * g = h i ^ 2 * germ (1+4*w)
  rw [← inv, eqn i, hw, Units.val_mul, map_mul]
  ring

end ModularCurve.IgusaScheme
