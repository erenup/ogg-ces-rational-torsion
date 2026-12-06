import OggCES.DyadicModularTwist
import OggCES.DyadicModelSquareCharts

/-! # Mod-four square lifts on the actual modular curve give an étale normalization -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace OggCES.DyadicCover OggCES.DyadicPicard
open AlgebraicCurve.SemistableModel
namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP

set_option backward.isDefEq.respectTransparency.types false in
/-- Modulo-four square lifts produce an affine Kummer chart about every
point of the integral modular curve. -/
theorem local_charts_of_mod_four_square_lifts (N : ℕ) [NeZero N] :
    let _ := isIntegral N 2
    let X := ModularCurve.IgusaScheme N 2
    let F := modFourProjection N
    ∀ (V : X.OrderedAffineCover) (u : ∀ i, (Γ(X,V.U i))ˣ) (g : X.functionFieldˣ),
      (∀ (i : V.ι) (η : genericPoint X ∈ V.U i), ∃ h : X.functionFieldˣ, g = h^2 * genericUnit η (u i)) →
      ∀ c : (baseRing 2)ˣ, (∀ i, ∃ b : (Γ(modFourCurve N,F ⁻¹ᵁ V.U i))ˣ,
        (F.app (V.U i)).hom (u i).val = restrictSection (X := modFourCurve N)
          (le_top : F ⁻¹ᵁ V.U i ≤ ⊤) (modFourScalar N c.val) * b.val^2) →
      let a := baseToFunctionField (igusaTo N 2) (c⁻¹).val * g.val
      HasLocalSquareCharts a := by
  intro integral X F V u g meromorphic c lift a
  exact local_square_charts_of_mod_four (igusaTo N 2) V u g meromorphic c lift

set_option backward.isDefEq.respectTransparency.types false in
/-- A single base scalar and square lifts on the mod-four affine opens
suffice for the normalization on the entire integral modular curve. The
lifts need only be units on the mod-four fibre. -/
theorem finite_etale_of_mod_four_square_lifts (N : ℕ) [NeZero N] :
    let _ := isIntegral N 2
    let X := ModularCurve.IgusaScheme N 2
    let F := modFourProjection N
    ∀ (V : X.OrderedAffineCover) (u : ∀ i, (Γ(X,V.U i))ˣ) (g : X.functionFieldˣ),
      (∀ (i : V.ι) (η : genericPoint X ∈ V.U i), ∃ h : X.functionFieldˣ, g = h^2 * genericUnit η (u i)) →
      ∀ c : (baseRing 2)ˣ, (∀ i, ∃ b : (Γ(modFourCurve N,F ⁻¹ᵁ V.U i))ˣ,
        (F.app (V.U i)).hom (u i).val = restrictSection (X := modFourCurve N)
          (le_top : F ⁻¹ᵁ V.U i ≤ ⊤) (modFourScalar N c.val) * b.val^2) →
      let a := baseToFunctionField (igusaTo N 2) (c⁻¹).val * g.val
      IsFinite (genericMap a).fromNormalization ∧ Etale (genericMap a).fromNormalization := by
  intro integral X F V u g meromorphic c lift a
  have charts := local_charts_of_mod_four_square_lifts N V u g meromorphic c lift
  choose W hx hW using charts
  apply finite_etale_dyadic_normalization N a W _ hW
  exact top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hx x⟩)

end ModularCurve.IgusaScheme
