import OggCES.GammaOneArithmeticFixed
import OggCES.GammaOneDilationGroup
import OggCES.EvenIndexTwoTools

/-! # Translation and descent to the rational function field of X₁(M) -/

noncomputable section
namespace OggCES.J1.Dilation

open Matrix ModularGroup CongruenceSubgroup ModularCurve OggCES.J0 CongruenceFourier
  CubicDescent OggCES.J1.Fourier
open scoped MatrixGroups

/-- Dividing the argument of a Γ₁(rM)-invariant tower element gives an
invariant for the integral conjugate of Γ₁(rM). -/
theorem divided_shifted_invariant {r M : ℕ} (hr : 0 < r) {x : tower}
    (hx : x ∈ slashFixed (Gamma1 (r*M))) :
    towerDivide hr x ∈ slashFixed (shiftedGammaOne r M) := by
  rintro h ⟨g,hg,rel⟩
  rw [← divide_slash hr rel, hx g hg]

/-- When p divides M, translation is the remaining invariance condition for
the divided function to be invariant at level M. -/
theorem divided_fixed_iff_translation {p M : ℕ} (hp : 0 < p) (level : p ∣ M)
    {x : tower} (hx : x ∈ slashFixed (Gamma1 (p*M))) :
    towerDivide hp x ∈ slashFixed (Gamma1 M) ↔
      modularSlash T (towerDivide hp x) = towerDivide hp x := by
  constructor
  · intro fixed
    exact fixed T (gammaOne_entries.mpr (by simp [T]))
  · intro hT g hg
    rw [← generated_by_translation hp level] at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | hg
      · exact hT
      · exact divided_shifted_invariant hp hx g hg
    | one => exact modularSlash_one _
    | mul g h _ _ a b => rw [modularSlash_mul,a,b]
    | inv g _ a =>
      calc
        modularSlash g⁻¹ (towerDivide hp x) =
            modularSlash g⁻¹ (modularSlash g (towerDivide hp x)) := by rw [a]
        _ = _ := by rw [← modularSlash_mul, mul_inv_cancel, modularSlash_one]

/-- A rational modular function at level pM, after z ↦ z/p, descends to a
unique rational function on X₁(M) precisely when it is translation-invariant. -/
theorem arithmetic_dilation_descent {p M : ℕ} [NeZero M] [NeZero (p*M)]
    (hp : 0 < p) (level : p ∣ M) (f : x1FunctionField (p*M)) :
    (∃! g : x1FunctionField M,
      (towerEmbedding M g).val = towerDivide hp (towerEmbedding (p*M) f).val) ↔
      modularSlash T (towerDivide hp (towerEmbedding (p*M) f).val) =
        towerDivide hp (towerEmbedding (p*M) f).val := by
  let x := (towerEmbedding (p*M) f).val
  have rational : ∀ σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants,
      towerGalois σ (towerDivide hp x) = towerDivide hp x := by
    intro σ
    apply Subtype.ext
    rw [towerGalois_val]
    exact (DyadicCharacter.RationalTower.divide hp (x := x) (towerEmbedding_galois (p*M) f)) _
  have fixed := divided_fixed_iff_translation hp level (x := x) (towerEmbedding (p*M) f).property
  constructor
  · intro ex
    have both := (gammaOne_rational_fixed M (towerDivide hp x)).mpr ex.exists
    exact fixed.mp both.1
  · intro trans
    obtain ⟨g,hg⟩ := (gammaOne_rational_fixed M (towerDivide hp x)).mp ⟨fixed.mpr trans,rational⟩
    refine ⟨g,hg,?_⟩
    intro h hh
    apply (towerEmbedding M).injective
    exact Subtype.ext (hh.trans hg.symm)

end OggCES.J1.Dilation

