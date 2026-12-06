import OggCES.DyadicOrderedGluing
import Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections
import Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
import Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_exists_isUnit_smul_eq
import Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_isFrameOn_of_pullback_iso_unit
import Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_orderedAffineCover_nonempty_cechTrivialisation_comap_of_isInvertible

/-! # Regular generating sections and coefficients of a square trivialization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory
namespace OggCES.DyadicPicard
open Scheme.Modules
variable {X Y : Scheme.{0}} {L : X.Modules} {U V W : X.Opens}

/-- Restriction of an actual local section of a line. -/
abbrev lineRes (h : V ≤ U) (s : Γ(L,U)) : Γ(L,V) := L.presheaf.map (homOfLE h).op s

theorem lineRes_self (s : Γ(L,U)) : lineRes (le_refl U) s = s := by
  change L.presheaf.map (𝟙 (Opposite.op U)) s = _
  rw [L.presheaf.map_id]
  rfl

/-- An actual trivialization on an affine cover gives sections generating
the original invertible sheaf on every subopen of each chart. -/
theorem exists_regular_frames [CompactSpace X] (L : X.Modules) (hL : IsInvertible L) :
    ∃ (V : X.OrderedAffineCover) (s : ∀ i, Γ(L,V.U i)), ∀ i, IsFrameOn (s i) (V.U i) := by
  obtain ⟨V,⟨τ⟩⟩ := exists_orderedAffineCover_nonempty_cechTrivialisation_comap_of_isInvertible (𝟙 X) L hL
  choose s hs using fun i ↦ exists_isFrameOn_of_pullback_iso_unit ((V.comap (𝟙 X)).U i) (τ i)
  exact ⟨V.comap (𝟙 X),s,hs⟩

/-- Compare two actual section generators on any common subopen. -/
theorem regular_frame_change (i : W ≤ U) (j : W ≤ V) {s : Γ(L,U)} {t : Γ(L,V)}
    (hs : IsFrameOn s U) (ht : IsFrameOn t V) :
    ∃ b : (Γ(X,W))ˣ, lineRes i s = b.val • lineRes j t := by
  have hu := ((hs.map (homOfLE i)).mono i)
  have hv := ((ht.map (homOfLE j)).mono j)
  obtain ⟨b,hb,eqn⟩ := hv.exists_isUnit_smul_eq hu (W := W) le_rfl le_rfl
  change b • lineRes (le_refl W) (lineRes j t) = lineRes (le_refl W) (lineRes i s) at eqn
  rw [lineRes_self,lineRes_self] at eqn
  exact ⟨hb.unit,hb.unit_spec.symm ▸ eqn.symm⟩

/-- A frame of the structure sheaf is a regular unit. -/
theorem unit_of_structure_frame {a : Γ(X,U)} (ha : IsFrameOn (M := 𝟙_ X.Modules) a U) : IsUnit a := by
  obtain ⟨r,hr⟩ := (ha.bijective (W := U) le_rfl le_rfl).surjective (unitSection U)
  change r * (X.presheaf.map (𝟙 (Opposite.op U))).hom a = 1 at hr
  rw [X.presheaf.map_id] at hr
  exact isUnit_iff_exists_inv.mpr ⟨r,(mul_comm _ _).trans hr⟩

/-- The quadratic form on regular sections from one square trivialization. -/
def squareValue (ψ : L ⊗ L ≅ 𝟙_ _) (s : Γ(L,U)) : Γ(X,U) :=
  ψ.hom.app U (tensorSections s s)

theorem trivialization_res (δ : L ≅ 𝟙_ _) (i : V ≤ U) (s : Γ(L,U)) :
    restrictSection i (δ.hom.app U s : Γ(X,U)) = δ.hom.app V (lineRes i s) := by
  have h := ConcreteCategory.congr_hom (δ.hom.mapPresheaf.naturality (homOfLE i).op) s
  exact h.symm

theorem squareValue_res (ψ : L ⊗ L ≅ 𝟙_ _) (i : V ≤ U) (s : Γ(L,U)) :
    restrictSection i (squareValue ψ s) = squareValue ψ (lineRes i s) := by
  change restrictSection i (ψ.hom.app U (tensorSections s s) : Γ(X,U)) = _
  rw [trivialization_res]
  exact congrArg (ψ.hom.app V) (map_tensorSections (homOfLE i) s s)

theorem squareValue_smul (ψ : L ⊗ L ≅ 𝟙_ _) (a : Γ(X,U)) (s : Γ(L,U)) :
    squareValue ψ (a • s) = a^2 * squareValue ψ s := by
  change ψ.hom.app U (tensorSections (a • s) (a • s)) = _
  rw [tensorSections_smul_left,tensorSections_smul_right,Hom.app_smul,Hom.app_smul]
  change a * (a * squareValue ψ s) = a^2 * squareValue ψ s
  ring

theorem squareValue_isUnit (ψ : L ⊗ L ≅ 𝟙_ _) {s : Γ(L,U)} (hs : IsFrameOn s U) :
    IsUnit (squareValue ψ s) := unit_of_structure_frame ((hs.tensorSections hs).map_iso ψ)

/-- A common change of frames acts quadratically on the integral
coefficients and linearly on the coefficients of a trivial test fibre. -/
theorem regular_frame_coefficients (ψ : L ⊗ L ≅ 𝟙_ _) (f : Y ⟶ X)
    (δ : (pullback f).obj L ≅ 𝟙_ _) (i : W ≤ U) (j : W ≤ V)
    {s : Γ(L,U)} {t : Γ(L,V)} (hs : IsFrameOn s U) (ht : IsFrameOn t V) :
    ∃ b : (Γ(X,W))ˣ, lineRes i s = b.val • lineRes j t ∧
      restrictSection i (squareValue ψ s) = b.val^2 * restrictSection j (squareValue ψ t) ∧
      restrictSection (f.preimage_mono i) (δ.hom.app _ (pullbackLocalSection f s) : Γ(Y,f ⁻¹ᵁ U)) =
        (f.app W).hom b.val * restrictSection (f.preimage_mono j) (δ.hom.app _ (pullbackLocalSection f t) : Γ(Y,f ⁻¹ᵁ V)) := by
  obtain ⟨b,hb⟩ := regular_frame_change i j hs ht
  refine ⟨b,hb,?_,?_⟩
  · rw [squareValue_res,squareValue_res,hb,squareValue_smul]
  · rw [trivialization_res,trivialization_res]
    unfold lineRes
    rw [map_homOfLE_pullbackLocalSection f i,map_homOfLE_pullbackLocalSection f j]
    change δ.hom.app _ (pullbackLocalSection f (lineRes i s)) = _
    rw [hb,pullbackLocalSection_smul,Hom.app_smul]
    rfl

end OggCES.DyadicPicard
