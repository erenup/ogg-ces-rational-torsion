import OggCES.GammaOneArithmeticDilation

/-! # The dilation embedding of the rational function fields of X₁ -/

noncomputable section
namespace OggCES.J1.Dilation

open ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open scoped MatrixGroups

/-- In the divided coordinate the full shifted subgroup gives exactly the
upper-level invariants, for arbitrary positive dilation factor. -/
theorem divide_mem_shifted_iff {r M : ℕ} (hr : 0 < r) (x : tower) :
    towerDivide hr x ∈ slashFixed (shiftedGammaOne r M) ↔ x ∈ slashFixed (Gamma1 (r*M)) := by
  refine ⟨fun fixed g hg ↦ ?_,divided_shifted_invariant hr⟩
  obtain ⟨h,⟨_,rel⟩,_⟩ := dilation_existsUnique hr g (Gamma1_in_Gamma0 _ hg)
  apply (towerDivide hr).injective
  rw [divide_slash hr rel]
  exact fixed h ⟨g,hg,rel⟩

theorem multiply_fixed {r M : ℕ} (hr : 0 < r) {x : tower} (hx : x ∈ slashFixed (Gamma1 M)) :
    towerMultiply hr x ∈ slashFixed (Gamma1 (r*M)) := by
  apply (divide_mem_shifted_iff hr _).mp
  rw [towerDivide_multiply]
  exact fun g hg ↦ hx g (shifted_le hr hg)

/-- Pullback by z ↦ rz as a ring homomorphism between the arithmetic
function fields. Both source and target carry rational Fourier expansions. -/
def dilationPull {r M : ℕ} [NeZero M] [NeZero (r*M)] (hr : 0 < r) :
    x1FunctionField M →+* x1FunctionField (r*M) := by
  let embedding := (slashFixed (Gamma1 M)).subtype.comp (towerEmbedding M)
  let intoTower := (towerMultiply hr).comp embedding
  let mapToLevel := intoTower.codRestrict (rationalFixedField (r*M)) (fun f ↦ by
    apply (mem_rationalFixedField _ _).mpr
    refine ⟨multiply_fixed hr (towerEmbedding M f).property, fun σ ↦ ?_⟩
    apply Subtype.ext
    rw [towerGalois_val]
    exact (DyadicCharacter.RationalTower.multiply hr (x := embedding f) (towerEmbedding_galois M f)) _)
  exact (arithmeticTowerEquiv (r*M)).symm.toRingHom.comp mapToLevel

theorem dilationPull_tower {r M : ℕ} [NeZero M] [NeZero (r*M)] (hr : 0 < r) (f : x1FunctionField M) :
    (towerEmbedding (r*M) (dilationPull hr f)).val = towerMultiply hr (towerEmbedding M f).val := by
  change ((arithmeticTowerEquiv (r*M)) ((arithmeticTowerEquiv (r*M)).symm _)).val = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem divide_dilationPull {r M : ℕ} [NeZero M] [NeZero (r*M)] (hr : 0 < r) (f : x1FunctionField M) :
    towerDivide hr (towerEmbedding (r*M) (dilationPull hr f)).val = (towerEmbedding M f).val := by
  rw [dilationPull_tower,towerDivide_multiply]

end OggCES.J1.Dilation

