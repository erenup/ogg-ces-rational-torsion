import Definitions.Def_AlgebraicGeometry_OrderedAffineCoverCech
import Mathlib.AlgebraicGeometry.FunctionField

/-! # A meromorphic radicand from local square coefficients -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace OggCES.DyadicPicard

variable {X : Scheme.{0}} [IsIntegral X]

/-- The generic value of a regular unit on an open containing the generic point. -/
def genericUnit {U : X.Opens} (η : genericPoint X ∈ U) (u : (Γ(X,U))ˣ) : X.functionFieldˣ :=
  Units.map (X.presheaf.germ U (genericPoint X) η).hom.toMonoidHom u

/-- Ratios which are squares on the ordered double intersections define
one meromorphic square class on the curve. Empty members of the cover are allowed. -/
theorem exists_generic_radicand (V : X.OrderedAffineCover) (u : ∀ i, (Γ(X,V.U i))ˣ)
    (overlap : ∀ s : V.Idx 1, ∃ t : Γ(X,V.inter s),
      (X.presheaf.map (homOfLE (V.inter_le s 0)).op).hom (u (s.1 0)).val =
      t ^ 2 * (X.presheaf.map (homOfLE (V.inter_le s 1)).op).hom (u (s.1 1)).val) :
    ∃ g : X.functionFieldˣ, ∀ (i : V.ι) (η : genericPoint X ∈ V.U i),
      ∃ h : X.functionFieldˣ, g = h^2 * genericUnit η (u i) := by
  have ordered {i j : V.ι} (ij : i < j) (hi : genericPoint X ∈ V.U i) (hj : genericPoint X ∈ V.U j) :
      ∃ h : X.functionFieldˣ, genericUnit hi (u i) = h^2 * genericUnit hj (u j) := by
    let s : V.Idx 1 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr fun p ↦ by fin_cases p; exact ij⟩
    have e : V.inter s = V.U i ⊓ V.U j := le_antisymm (le_inf (V.inter_le s 0) (V.inter_le s 1))
      (le_iInf fun p ↦ by fin_cases p; exact inf_le_left; exact inf_le_right)
    have η : genericPoint X ∈ V.inter s := e ▸ And.intro hi hj
    let germ := (X.presheaf.germ (V.inter s) (genericPoint X) η).hom
    obtain ⟨t,ht⟩ := overlap s
    have r (p : Fin 2) : germ ((X.presheaf.map (homOfLE (V.inter_le s p)).op).hom (u (s.1 p)).val) =
        (genericUnit ((V.inter_le s p) η) (u (s.1 p))).val :=
      X.presheaf.germ_res_apply (homOfLE (V.inter_le s p)) (genericPoint X) η _
    have equation := congrArg germ ht
    rw [map_mul, map_pow, r 0, r 1] at equation
    change (genericUnit hi (u i)).val = germ t ^ 2 * (genericUnit hj (u j)).val at equation
    have nz : germ t ≠ 0 := by
      intro ht0
      rw [ht0, zero_pow (by decide : 2 ≠ 0), zero_mul] at equation
      exact (genericUnit hi (u i)).ne_zero equation
    exact ⟨Units.mk0 (germ t) nz, Units.ext equation⟩
  have η : genericPoint X ∈ ⨆ i, V.U i := by rw [V.iSup_eq_top]; trivial
  obtain ⟨i₀,η₀⟩ := Opens.mem_iSup.mp η
  refine ⟨genericUnit η₀ (u i₀), fun i hi ↦ ?_⟩
  rcases lt_trichotomy i₀ i with lt | rfl | gt
  · exact ordered lt η₀ hi
  · exact ⟨1, by rw [one_pow, one_mul]⟩
  · obtain ⟨h,hh⟩ := ordered gt hi η₀
    exact ⟨h⁻¹, by rw [hh, inv_pow, inv_mul_cancel_left]⟩

end OggCES.DyadicPicard
