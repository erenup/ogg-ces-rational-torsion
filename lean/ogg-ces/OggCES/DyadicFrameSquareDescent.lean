import OggCES.DyadicCechSquares
import OggCES.DyadicFibreSquares
import OggCES.DyadicFrameRadicand

/-! # Descent of square coefficients from the integral line modulo four -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace OggCES.DyadicPicard
variable {X Y Z : Scheme.{0}}

abbrev pullUnits (f : Y ⟶ X) (U : X.Opens) := Units.map (f.app U).hom.toMonoidHom
abbrev resUnits {U V : X.Opens} (h : V ≤ U) := Units.map (restrictSection h).toMonoidHom

theorem pullUnits_resUnits (f : Y ⟶ X) {U V : X.Opens} (h : V ≤ U) (u : (Γ(X,U))ˣ) :
    pullUnits f V (resUnits h u) = resUnits (f.preimage_mono h) (pullUnits f U u) :=
  Units.ext (pull_restriction f h u.val)

/-- The very same integral frames give local square representatives of one
meromorphic radicand, on every chart with a generic point. -/
theorem SquareFrames.exists_meromorphic [IsIntegral X] {f : Z ⟶ X} [IsAffineHom f]
    {V : X.OrderedAffineCover} {L : X.Modules} (data : SquareFrames f V L) :
    ∃ g : X.functionFieldˣ, ∀ (i : V.ι) (η : genericPoint X ∈ V.U i),
      ∃ h : X.functionFieldˣ, g = h^2 * genericUnit η (data.coefficient i) :=
  exists_generic_radicand V data.coefficient fun s ↦ ⟨data.frame.transition s,data.square s⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A common square transition and a matching linear transition on the
special fibre give a global comparison unit on the mod-four scheme. -/
theorem exists_mod_four_unit_of_square_transitions (P : Y ⟶ X) (G : Z ⟶ Y) [IsAffineHom P]
    (V : X.OrderedAffineCover) (a : ∀ i, (Γ(X,V.U i))ˣ)
    (v : ∀ i, (Γ(Z,(G ≫ P) ⁻¹ᵁ V.U i))ˣ)
    (transitions : ∀ s : V.Idx 1, ∃ t : (Γ(X,V.inter s))ˣ,
      resUnits (V.inter_le s 0) (a (s.1 0)) = t^2 * resUnits (V.inter_le s 1) (a (s.1 1)) ∧
      resUnits ((G ≫ P).preimage_mono (V.inter_le s 0)) (v (s.1 0)) =
        pullUnits (G ≫ P) (V.inter s) t * resUnits ((G ≫ P).preimage_mono (V.inter_le s 1)) (v (s.1 1)))
    (four : ∀ U : Y.Opens, (4:Γ(Y,U)) = 0)
    (onto : ∀ i, Function.Surjective (pullUnits G (P ⁻¹ᵁ V.U i)))
    (ker : ∀ s : V.Idx 1, RingHom.ker (G.app (P ⁻¹ᵁ V.inter s)).hom ≤ Ideal.span {(2:Γ(Y,P ⁻¹ᵁ V.inter s))}) :
    ∃ c : (Γ(Y,⊤))ˣ, ∀ i, ∃ b : (Γ(Y,P ⁻¹ᵁ V.U i))ˣ,
      pullUnits P (V.U i) (a i) = resUnits le_top c * b^2 := by
  choose b hb using fun i ↦ onto i (v i)
  let u i := pullUnits P (V.U i) (a i)
  let corrected (i : V.ι) := u i / (b i)^2
  have edges (s : V.Idx 1) :
      edgeRestriction (V.comap P) s 0 (corrected (s.1 0)).val =
        edgeRestriction (V.comap P) s 1 (corrected (s.1 1)).val := by
    obtain ⟨t,integral,special⟩ := transitions s
    let r (j : Fin 2) := resUnits (P.preimage_mono (V.inter_le s j))
    let q := (G.app (P ⁻¹ᵁ V.inter s)).hom
    let t₄ := pullUnits P (V.inter s) t
    have square : r 0 (u (s.1 0)) = t₄^2 * r 1 (u (s.1 1)) := by
      have e := congrArg (pullUnits P (V.inter s)) integral
      simpa only [map_mul,map_pow,pullUnits_resUnits] using e
    have readFrame (j : Fin 2) : q (r j (b (s.1 j))).val =
        restrictSection ((G ≫ P).preimage_mono (V.inter_le s j)) (v (s.1 j)).val := by
      change (pullUnits G _ (resUnits (P.preimage_mono (V.inter_le s j)) (b (s.1 j)))).val = _
      rw [pullUnits_resUnits, hb]
      rfl
    have fibre : q (r 0 (b (s.1 0))).val = q t₄.val * q (r 1 (b (s.1 1))).val := by
      rw [readFrame,readFrame]
      exact congrArg Units.val special
    have e := correct_square_coefficients_mod_four q (four _) (ker s) t₄ _ _ _ _ square fibre
    apply edge_eq_of_preimage_edge_eq P V s
    have ej : r 0 (corrected (s.1 0)) = r 1 (corrected (s.1 1)) := by
      simpa only [corrected,map_div,map_pow] using e
    exact congrArg Units.val ej
  obtain ⟨c,hc⟩ := glue_units_of_ordered_edges (V.comap P) (four ⊤) corrected edges
  refine ⟨c,fun i ↦ ⟨b i,?_⟩⟩
  change u i = resUnits (X := Y) le_top c * b i^2
  rw [show resUnits (X := Y) (le_top : P ⁻¹ᵁ V.U i ≤ ⊤) c = corrected i from hc i]
  exact (div_mul_cancel (u i) (b i^2)).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Correct the integral square coefficients on the mod-four scheme by
lifts of the special-fibre frames. They then glue to a single global unit. -/
theorem SquareFrames.exists_mod_four_unit (P : Y ⟶ X) (G : Z ⟶ Y) [IsAffineHom P] [IsAffineHom G]
    {V : X.OrderedAffineCover} {L : X.Modules} (data : SquareFrames (G ≫ P) V L)
    (four : ∀ U : Y.Opens, (4:Γ(Y,U)) = 0)
    (onto : ∀ i, Function.Surjective (pullUnits G (P ⁻¹ᵁ V.U i)))
    (ker : ∀ s : V.Idx 1, RingHom.ker (G.app (P ⁻¹ᵁ V.inter s)).hom ≤ Ideal.span {(2:Γ(Y,P ⁻¹ᵁ V.inter s))}) :
    ∃ c : (Γ(Y,⊤))ˣ, ∀ i, ∃ b : (Γ(Y,P ⁻¹ᵁ V.U i))ˣ,
      pullUnits P (V.U i) (data.coefficient i) = resUnits le_top c * b^2 := by
  apply exists_mod_four_unit_of_square_transitions P G V data.coefficient data.fibreCoefficient _ four onto ker
  intro s
  have unit := (Scheme.Modules.CechTrivialisation.isUnit_transition_and_transition_face_mul_eq V L data.frame).1 s
  refine ⟨unit.unit,Units.ext ?_,Units.ext ?_⟩
  · change edgeRestriction V s 0 (data.coefficient (s.1 0)).val = unit.unit.val^2 * _
    rw [unit.unit_spec]
    exact data.square s
  · have e := pull_edge_relation (G ≫ P) V s
      (data.fibreCoefficient (s.1 0)).val (data.fibreCoefficient (s.1 1)).val
      (((G ≫ P).app (V.inter s)).hom (data.frame.transition s)) (data.fibre s)
    change restrictSection ((G ≫ P).preimage_mono (V.inter_le s 0)) (data.fibreCoefficient (s.1 0)).val =
      ((G ≫ P).app (V.inter s)).hom unit.unit.val *
        restrictSection ((G ≫ P).preimage_mono (V.inter_le s 1)) (data.fibreCoefficient (s.1 1)).val
    rw [unit.unit_spec]
    exact e

end OggCES.DyadicPicard
