import OggCES.DyadicOrderedGluing
import Theorems.Thm_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_tensor_forall_transition_eq_mul
import Theorems.Thm_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_comap_transition
import Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_orderedAffineCover_nonempty_cechTrivialisation_comap_of_isInvertible
import P2M.Sol.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation

/-! # Actual local square coefficients and their special-fibre frames -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

namespace OggCES.DyadicPicard
universe u
variable {Y T : Scheme.{u}}

open P2MW.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.PV1D1 in
/-- Comparing local frames to one global frame gives regular units and an
identity on each overlap of the cover. -/
theorem local_units_of_global_frame {V : Y.OrderedAffineCover} {L : Y.Modules}
    (τ : Scheme.Modules.CechTrivialisation V L) (ψ : L ≅ SheafOfModules.unit Y.ringCatSheaf) :
    ∃ u : ∀ i, (Γ(Y,V.U i))ˣ, ∀ s : V.Idx 1,
      edgeRestriction V s 0 (u (s.1 0)).val = τ.transition s * edgeRestriction V s 1 (u (s.1 1)).val := by
  refine ⟨fun i ↦ (isUnit_disc τ ψ i).unit, fun s ↦ ?_⟩
  simpa only [IsUnit.unit_spec] using (transition_mul_disc_res τ ψ s).symm

/-- The units come from the same local frames before and after restriction.
The square trivialization supplies their square transition law on Y, and
the given trivialization over T gives the unsquared transition law there. -/
structure SquareFrames (F : T ⟶ Y) [IsAffineHom F] (V : Y.OrderedAffineCover) (L : Y.Modules) where
  frame : Scheme.Modules.CechTrivialisation V L
  coefficient : ∀ i, (Γ(Y,V.U i))ˣ
  fibreCoefficient : ∀ i, (Γ(T,(V.comap F).U i))ˣ
  square : ∀ s : V.Idx 1, edgeRestriction V s 0 (coefficient (s.1 0)).val =
    frame.transition s ^ 2 * edgeRestriction V s 1 (coefficient (s.1 1)).val
  fibre : ∀ s : V.Idx 1, edgeRestriction (V.comap F) s 0 (fibreCoefficient (s.1 0)).val =
    (T.presheaf.map (homOfLE (V.comap_inter_le F s)).op).hom ((F.app (V.inter s)).hom (frame.transition s)) *
      edgeRestriction (V.comap F) s 1 (fibreCoefficient (s.1 1)).val

/-- A square-trivial line bundle trivial on a test fibre gives these units
on a single finite affine cover of the original curve. -/
theorem exists_square_frames [CompactSpace Y] (F : T ⟶ Y) [IsAffineHom F] (L : Y.Modules)
    (line : Scheme.Modules.IsInvertible L) (square : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (fibre : Nonempty ((Scheme.Modules.pullback F).obj L ≅ 𝟙_ _)) :
    ∃ V : Y.OrderedAffineCover, Nonempty (SquareFrames F V L) := by
  obtain ⟨V₀,⟨τ⟩⟩ := Scheme.Modules.exists_orderedAffineCover_nonempty_cechTrivialisation_comap_of_isInvertible
    (𝟙 Y) L line
  let V := V₀.comap (𝟙 Y)
  obtain ⟨σ,hs⟩ := Scheme.Modules.CechTrivialisation.exists_tensor_forall_transition_eq_mul V L L τ τ
  obtain ⟨u,hu⟩ := local_units_of_global_frame σ square.some
  obtain ⟨v,hv⟩ := local_units_of_global_frame (τ.comap F) fibre.some
  refine ⟨V, ⟨⟨τ,u,v,?_,?_⟩⟩⟩
  · intro s
    simpa only [hs, pow_two] using hu s
  · intro s
    rw [← Scheme.Modules.CechTrivialisation.comap_transition F V L τ s]
    exact hv s

end OggCES.DyadicPicard
