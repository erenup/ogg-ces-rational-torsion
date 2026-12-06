import OggCES.GammaOneDegreeComparison
import OggCES.GammaOneFixedPointDescent
import Theorems.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gamma1_eq_index

/-! # The Γ₁(N) fixed fields and the arithmetic function field of X₁(N) -/

noncomputable section
namespace OggCES.J1.Fourier

open OggCES.J0 ModularCurve CongruenceSubgroup CongruenceFourier
open scoped MatrixGroups

/-- The degree of the upstream arithmetic curve after extending the constants. -/
theorem scalar_function_field_degree (N : ℕ) [NeZero N] :
    jLine.relfinrank (scalarField N) = (Gamma1 N ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))).index := by
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : IsAlgClosed algebraicConstants := IsAlgClosure.isAlgClosed ℚ
  let F := scalarField N
  let y : F := ⟨jqModC algebraicConstants,j_mem_scalarField N⟩
  let J := IntermediateField.adjoin algebraicConstants ({y} : Set F)
  have jmap : J.map F.val = jLine := by
    rw [show J = IntermediateField.adjoin algebraicConstants ({y} : Set F) from rfl,
      IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have topmap : (⊤ : IntermediateField algebraicConstants F).map F.val = F := by
    ext z
    constructor
    · rintro ⟨v,_,rfl⟩
      exact v.property
    · intro hz
      exact ⟨⟨z,hz⟩, trivial, rfl⟩
  have rank := IntermediateField.relfinrank_map_map J (⊤ : IntermediateField algebraicConstants F) F.val
  rw [jmap, topmap, IntermediateField.relfinrank_top_right] at rank
  exact rank.trans (finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gamma1_eq_index
    algebraicConstants N y rfl)

/-- The Γ₁(N)-invariant functions in the congruence tower are precisely the
functions of the arithmetic curve after extending its constants. -/
theorem gammaOne_scalar_fixed (N : ℕ) [NeZero N] :
    (slashFixed (Gamma1 N)).map tower.subtype = scalarImage N :=
  scalarImage_eq_of_degree N (scalar_function_field_degree N)

/-- Descent from the full congruence tower to the actual rational function field
of X₁(N) holds at every positive level in the original width-one coordinate. -/
theorem gammaOne_rational_fixed (N : ℕ) [NeZero N] (x : tower) :
    (x ∈ slashFixed (Gamma1 N) ∧ ∀ σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants,
      towerGalois σ x = x) ↔ ∃ q : x1FunctionField N, (towerEmbedding N q).val = x := by
  have equivalent : x ∈ slashFixed (Gamma1 N) ↔ x.val ∈ scalarImage N := by
    rw [← gammaOne_scalar_fixed]
    refine ⟨fun h ↦ ⟨x,h,rfl⟩,?_⟩
    rintro ⟨v,hv,eqn⟩
    exact (Subtype.ext eqn : v = x) ▸ hv
  rw [equivalent]
  exact scalarImage_fixed_iff N x

/-- The simultaneous modular and Galois invariants inside the full tower. -/
def rationalFixedField (N : ℕ) : Subfield tower :=
  slashFixed (Gamma1 N) ⊓ FixedPoints.subfield towerGalois.range tower

theorem mem_rationalFixedField (N : ℕ) (x : tower) :
    x ∈ rationalFixedField N ↔ x ∈ slashFixed (Gamma1 N) ∧
      ∀ σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants, towerGalois σ x = x := by
  constructor
  · rintro ⟨hm,hg⟩
    exact ⟨hm, fun σ ↦ hg ⟨towerGalois σ,σ,rfl⟩⟩
  · rintro ⟨hm,hg⟩
    refine ⟨hm,?_⟩
    rintro ⟨_,σ,rfl⟩
    exact hg σ

/-- Fourier expansion gives a field isomorphism, with its specified action on elements. -/
def arithmeticTowerEquiv (N : ℕ) [NeZero N] : x1FunctionField N ≃+* rationalFixedField N :=
  let inclusion := (slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N)
  let e := inclusion.codRestrict (rationalFixedField N) fun q ↦
    (mem_rationalFixedField N _).mpr ⟨(towerEmbedding N q).property,towerEmbedding_fixed N q⟩
  RingEquiv.ofBijective e ⟨e.injective, fun x ↦ by
    obtain ⟨q,hq⟩ := (gammaOne_rational_fixed N x.val).mp ((mem_rationalFixedField N x.val).mp x.property)
    exact ⟨q,Subtype.ext hq⟩⟩

theorem arithmeticTowerEquiv_val (N : ℕ) [NeZero N] (q : x1FunctionField N) :
    ((arithmeticTowerEquiv N q).val).val = laurentAt one_pos (FourierBaseChange.coefficients ℂ q.val) :=
  towerEmbedding_val N q

end OggCES.J1.Fourier

