import OggCES.DyadicUnitGluing
import Definitions.Def_AlgebraicGeometry_OrderedAffineCoverComap

/-! # Regular functions on the ordered intersections and their base changes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace OggCES.DyadicPicard

universe u
/-- Restriction to a face of an ordered double intersection. -/
abbrev edgeRestriction {Y : Scheme.{u}} (V : Y.OrderedAffineCover) (s : V.Idx 1) (j : Fin 2) :=
  (Y.presheaf.map (homOfLE (V.inter_le s j)).op).hom

variable {X Y : Scheme.{0}}

theorem restrict_twice {U V W : X.Opens} (a : V ≤ U) (b : W ≤ V) (x : Γ(X,U)) :
    restrictSection b (restrictSection a x) = restrictSection (b.trans a) x := by
  change (X.presheaf.map (homOfLE a).op ≫ X.presheaf.map (homOfLE b).op).hom x = _
  rw [← X.presheaf.map_comp]
  rfl

theorem pull_restriction (f : Y ⟶ X) {U V : X.Opens} (a : V ≤ U) (x : Γ(X,U)) :
    (f.app V).hom (restrictSection a x) = restrictSection (f.preimage_mono a) ((f.app U).hom x) :=
  congrArg (fun k : Γ(X,U) ⟶ Γ(Y,f ⁻¹ᵁ V) ↦ k.hom x) (f.naturality (homOfLE a).op)

/-- An equality on an ordered overlap of the pulled-back cover holds on
the inverse image of the original overlap, with its actual section ring. -/
theorem pull_edge_relation (f : Y ⟶ X) [IsAffineHom f] (V : X.OrderedAffineCover) (s : V.Idx 1)
    (a : Γ(Y,f ⁻¹ᵁ V.U (s.1 0))) (b : Γ(Y,f ⁻¹ᵁ V.U (s.1 1))) (t : Γ(Y,f ⁻¹ᵁ V.inter s))
    (eqn : edgeRestriction (V.comap f) s 0 a =
      restrictSection (V.comap_inter_le f s) t * edgeRestriction (V.comap f) s 1 b) :
    restrictSection (f.preimage_mono (V.inter_le s 0)) a = t * restrictSection (f.preimage_mono (V.inter_le s 1)) b := by
  let ρ := restrictSection (V.le_comap_inter f s)
  have l (j : Fin 2) (z : Γ(Y,f ⁻¹ᵁ V.U (s.1 j))) :
      ρ (edgeRestriction (V.comap f) s j z) = restrictSection (f.preimage_mono (V.inter_le s j)) z :=
    restrict_twice _ _ _
  have identity : ρ (restrictSection (V.comap_inter_le f s) t) = t := by
    rw [show ρ (restrictSection (V.comap_inter_le f s) t) = restrictSection (X := Y) le_rfl t from restrict_twice _ _ _]
    change (Y.presheaf.map (𝟙 _)).hom t = t
    rw [Y.presheaf.map_id]; rfl
  have h := congrArg ρ eqn
  rwa [map_mul, l 0, l 1, identity] at h

/-- The converse transfer for equality of two restrictions. -/
theorem edge_eq_of_preimage_edge_eq (f : Y ⟶ X) [IsAffineHom f] (V : X.OrderedAffineCover) (s : V.Idx 1)
    (a : Γ(Y,f ⁻¹ᵁ V.U (s.1 0))) (b : Γ(Y,f ⁻¹ᵁ V.U (s.1 1)))
    (eqn : restrictSection (f.preimage_mono (V.inter_le s 0)) a = restrictSection (f.preimage_mono (V.inter_le s 1)) b) :
    edgeRestriction (V.comap f) s 0 a = edgeRestriction (V.comap f) s 1 b := by
  let ρ := restrictSection (V.comap_inter_le f s)
  have l (j : Fin 2) (z : Γ(Y,f ⁻¹ᵁ V.U (s.1 j))) :
      ρ (restrictSection (f.preimage_mono (V.inter_le s j)) z) = edgeRestriction (V.comap f) s j z :=
    restrict_twice _ _ _
  exact (l 0 a).symm.trans ((congrArg ρ eqn).trans (l 1 b))

/-- Equality on increasing pairs gives equality on any common subopen,
and therefore one global unit of the mod-four scheme. -/
theorem glue_units_of_ordered_edges (V : X.OrderedAffineCover) (four : (4:Γ(X,⊤)) = 0)
    (u : ∀ i, (Γ(X,V.U i))ˣ)
    (eqn : ∀ s : V.Idx 1, edgeRestriction V s 0 (u (s.1 0)).val = edgeRestriction V s 1 (u (s.1 1)).val) :
    ∃ c : (Γ(X,⊤))ˣ, ∀ i, Units.map (restrictSection (X := X) (le_top : V.U i ≤ ⊤)).toMonoidHom c = u i := by
  have ordered {i j : V.ι} (ij : i < j) (W : X.Opens) (hi : W ≤ V.U i) (hj : W ≤ V.U j) :
      restrictSection hi (u i).val = restrictSection hj (u j).val := by
    let s : V.Idx 1 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr fun a ↦ by fin_cases a; exact ij⟩
    have sub : W ≤ V.inter s := le_iInf fun k ↦ by fin_cases k; exact hi; exact hj
    have e := congrArg (restrictSection sub) (eqn s)
    exact (restrict_twice (V.inter_le s 0) sub _).symm.trans (e.trans (restrict_twice (V.inter_le s 1) sub _))
  apply glue_square_units V.U V.iSup_eq_top four u
  intro i j
  refine ⟨0, ?_⟩
  simp only [mul_zero, add_zero, one_pow, one_mul]
  rcases lt_trichotomy i j with ijs | rfl | jis
  · exact ordered ijs _ _ _
  · rfl
  · exact (ordered jis _ _ _).symm

end OggCES.DyadicPicard
