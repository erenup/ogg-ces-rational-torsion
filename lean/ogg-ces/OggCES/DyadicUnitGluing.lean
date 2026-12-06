import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic.Ring

/-! # Gluing local units modulo four from transition functions modulo two -/

noncomputable section
namespace OggCES.DyadicPicard
open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{0}}

/-- Restriction of a regular function to an open subscheme. -/
abbrev restrictSection {V U : X.Opens} (h : V ≤ U) : Γ(X,U) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- In a sheaf of rings killed by four, changes of local frames congruent to
the identity modulo two have trivial square. The local units related by these
squares therefore give a single global unit. -/
theorem glue_square_units {ι : Type*} (U : ι → X.Opens) (cover : (⨆ i, U i) = ⊤)
    (four : (4 : Γ(X,⊤)) = 0) (u : ∀ i, (Γ(X,U i))ˣ)
    (transitions : ∀ i j, ∃ a : Γ(X,U i ⊓ U j),
      restrictSection inf_le_left (u i : Γ(X,U i)) =
        (1+2*a)^2 * restrictSection inf_le_right (u j : Γ(X,U j))) :
    ∃ v : (Γ(X,⊤))ˣ, ∀ i, Units.map (restrictSection (X := X) (le_top : U i ≤ ⊤)).toMonoidHom v = u i := by
  have eqn (i j : ι) :
      Units.map (restrictSection (X := X) (inf_le_left : U i ⊓ U j ≤ U i)).toMonoidHom (u i) =
        Units.map (restrictSection (X := X) (inf_le_right : U i ⊓ U j ≤ U j)).toMonoidHom (u j) := by
    obtain ⟨a, ha⟩ := transitions i j
    have h4 : (4 : Γ(X,U i ⊓ U j)) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (restrictSection (X := X) (le_top : U i ⊓ U j ≤ ⊤)) four
    have hs : (1+2*a)^2 = 1 := by
      calc
        _ = 1 + 4*(a+a^2) := by ring
        _ = 1 := by rw [h4, zero_mul, add_zero]
    apply Units.ext
    change restrictSection (X := X) (inf_le_left : U i ⊓ U j ≤ U i) (u i).val =
      restrictSection (X := X) (inf_le_right : U i ⊓ U j ≤ U j) (u j).val
    simpa only [hs, one_mul] using ha
  let incl (i : ι) : U i ⟶ ⊤ := homOfLE le_top
  have le : (⊤ : X.Opens) ≤ iSup U := cover.ge
  obtain ⟨v, hv, _⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf U ⊤ incl le
    (fun i ↦ (u i : Γ(X,U i))) (fun i j ↦ congrArg Units.val (eqn i j))
  obtain ⟨w, hw, _⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf U ⊤ incl le
    (fun i ↦ ((u i)⁻¹ : (Γ(X,U i))ˣ).val)
    (fun i j ↦ congrArg (fun t : (Γ(X,U i ⊓ U j))ˣ ↦ (t⁻¹).val) (eqn i j))
  have prod : v*w = 1 := by
    apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf U ⊤ incl le
    intro i
    let ρ : Γ(X,⊤) →+* Γ(X,U i) := restrictSection le_top
    calc
      ρ (v*w) = ρ v * ρ w := ρ.map_mul _ _
      _ = (u i).val * ((u i)⁻¹).val := congrArg₂ (· * ·) (hv i) (hw i)
      _ = 1 := (u i).val_inv
      _ = ρ 1 := ρ.map_one.symm
  exact ⟨Units.mkOfMulEqOne v w prod, fun i ↦ Units.ext (hv i)⟩

end OggCES.DyadicPicard

