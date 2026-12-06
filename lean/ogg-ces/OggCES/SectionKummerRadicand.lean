import OggCES.RegularLineFrames
import OggCES.DyadicFrameSquareDescent

/-! # A Kummer radicand computed from a regular generating section -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped MonoidalCategory
namespace OggCES.DyadicPicard
open Scheme.Modules
variable {X Y Z : Scheme.{0}} [IsIntegral X] {L : X.Modules}

/-- Generating sections on an affine cover, together with a square
trivialization and one chart on which to compute the generic value. -/
structure SectionRadicand (L : X.Modules) where
  cover : X.OrderedAffineCover
  sectionAt : ∀ i, Γ(L,cover.U i)
  frame : ∀ i, IsFrameOn (sectionAt i) (cover.U i)
  pairing : L ⊗ L ≅ 𝟙_ _
  origin : cover.ι
  origin_generic : genericPoint X ∈ cover.U origin

theorem exists_sectionRadicand [CompactSpace X] (L : X.Modules) (line : IsInvertible L)
    (pairing : Nonempty (L ⊗ L ≅ 𝟙_ _)) : Nonempty (SectionRadicand L) := by
  obtain ⟨V,s,hs⟩ := exists_regular_frames L line
  have mem : genericPoint X ∈ ⨆ i, V.U i := by rw [V.iSup_eq_top]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp mem
  exact ⟨⟨V,s,hs,pairing.some,i,hi⟩⟩

namespace SectionRadicand
variable (d : SectionRadicand L)

def coefficient (i : d.cover.ι) : (Γ(X,d.cover.U i))ˣ :=
  (squareValue_isUnit d.pairing (d.frame i)).unit

theorem coefficient_val (i : d.cover.ι) : (d.coefficient i).val = squareValue d.pairing (d.sectionAt i) :=
  (squareValue_isUnit d.pairing (d.frame i)).unit_spec

def radicand : X.functionFieldˣ := genericUnit d.origin_generic (d.coefficient d.origin)

/-- At the generic point the local coefficients differ by the square of
the same transition unit that changes the actual generating sections. -/
theorem change_on_origin (i : d.cover.ι) (η : genericPoint X ∈ d.cover.U i) :
    let W := d.cover.U d.origin ⊓ d.cover.U i
    ∃ b : (Γ(X,W))ˣ,
      lineRes (inf_le_left : W ≤ _) (d.sectionAt d.origin) = b.val • lineRes inf_le_right (d.sectionAt i) ∧
      d.radicand = (genericUnit (show genericPoint X ∈ W from ⟨d.origin_generic,η⟩) b)^2 * genericUnit η (d.coefficient i) := by
  intro W
  obtain ⟨b,hb⟩ := regular_frame_change (inf_le_left : W ≤ _) inf_le_right (d.frame d.origin) (d.frame i)
  refine ⟨b,hb,Units.ext ?_⟩
  have eqn : restrictSection (inf_le_left : W ≤ _) (d.coefficient d.origin).val =
      b.val^2 * restrictSection (inf_le_right : W ≤ _) (d.coefficient i).val := by
    rw [d.coefficient_val,d.coefficient_val,squareValue_res,squareValue_res,hb,squareValue_smul]
  have ηW : genericPoint X ∈ W := ⟨d.origin_generic,η⟩
  let germ := (X.presheaf.germ W (genericPoint X) ηW).hom
  have res {U : X.Opens} (j : W ≤ U) (a : Γ(X,U)) :
      germ (restrictSection j a) = (X.presheaf.germ U (genericPoint X) (j ηW)).hom a :=
    X.presheaf.germ_res_apply (homOfLE j) (genericPoint X) ηW a
  have h := congrArg germ eqn
  rw [map_mul,map_pow,res,res] at h
  exact h

theorem meromorphic (i : d.cover.ι) (η : genericPoint X ∈ d.cover.U i) :
    ∃ h : X.functionFieldˣ, d.radicand = h^2 * genericUnit η (d.coefficient i) := by
  obtain ⟨b,_,eqn⟩ := d.change_on_origin i η
  exact ⟨_,eqn⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual regular sections of a line trivial on the special fibre
supply the common unit required for mod-four descent. -/
theorem modFour_unit (P : Y ⟶ X) (G : Z ⟶ Y) [IsAffineHom P]
    (δ : (pullback (G ≫ P)).obj L ≅ 𝟙_ _)
    (four : ∀ U : Y.Opens, (4:Γ(Y,U)) = 0)
    (onto : ∀ i, Function.Surjective (pullUnits G (P ⁻¹ᵁ d.cover.U i)))
    (ker : ∀ s : d.cover.Idx 1, RingHom.ker (G.app (P ⁻¹ᵁ d.cover.inter s)).hom ≤ Ideal.span {(2:Γ(Y,P ⁻¹ᵁ d.cover.inter s))}) :
    ∃ c : (Γ(Y,⊤))ˣ, ∀ i, ∃ b : (Γ(Y,P ⁻¹ᵁ d.cover.U i))ˣ,
      pullUnits P (d.cover.U i) (d.coefficient i) = resUnits le_top c * b^2 := by
  let f := G ≫ P
  let v (i : d.cover.ι) : Γ(Z,f ⁻¹ᵁ d.cover.U i) := δ.hom.app _ (pullbackLocalSection f (d.sectionAt i))
  have hv (i : d.cover.ι) : IsUnit (v i) :=
    unit_of_structure_frame (((d.frame i).pullbackLocalSection f).map_iso δ)
  apply exists_mod_four_unit_of_square_transitions P G d.cover d.coefficient (fun i ↦ (hv i).unit) _ four onto ker
  intro s
  obtain ⟨t,_,eqn,sp⟩ := regular_frame_coefficients d.pairing f δ (d.cover.inter_le s 0)
    (d.cover.inter_le s 1) (d.frame (s.1 0)) (d.frame (s.1 1))
  refine ⟨t,Units.ext ?_,Units.ext ?_⟩
  · change restrictSection _ (d.coefficient _).val = t.val^2 * restrictSection _ (d.coefficient _).val
    rw [d.coefficient_val,d.coefficient_val]
    exact eqn
  · change restrictSection _ (hv _).unit.val = (f.app _).hom t.val * restrictSection _ (hv _).unit.val
    rw [IsUnit.unit_spec,IsUnit.unit_spec]
    exact sp

end SectionRadicand
end OggCES.DyadicPicard
