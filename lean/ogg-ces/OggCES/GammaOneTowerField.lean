import OggCES.GammaOneTowerGenerators
import OggCES.GammaOneIntegralFourier
import OggCES.GammaZeroRationalFixed
import OggCES.MarkedTowerGeneration

/-! # The actual arithmetic X₁(N) field in the congruence tower -/

noncomputable section
namespace OggCES.J1.Fourier

open OggCES.J0 ModularCurve CongruenceSubgroup CongruenceFourier
open UpperHalfPlane ModularForm Function
open scoped MatrixGroups

/-- Change the rational Laurent coefficients to complex coefficients, keeping the
width-one parameter of the arithmetic modular curve. -/
def ambientMap : LaurentSeries ℚ →+* PuiseuxAmbient :=
  (laurentAt one_pos).comp (FourierBaseChange.coefficients ℂ)

private theorem ratio_slash {N : ℕ} {k : ℤ} (f g : ModularForm (Gamma1 N) k)
    (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma1 N) :
    ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] γ = (f : ℍ → ℂ) / (g : ℍ → ℂ) := by
  funext z
  have finv : (f : ℍ → ℂ) ∣[k] γ = f := f.slash_action_eq' _ ⟨γ,hγ,rfl⟩
  have ginv : (g : ℍ → ℂ) ∣[k] γ = g := g.slash_action_eq' _ ⟨γ,hγ,rfl⟩
  have hf := congrFun finv z
  have hg := congrFun ginv z
  rw [SL_slash_apply] at hf hg ⊢
  simp only [Pi.div_apply, neg_zero, zpow_zero, mul_one]
  rw [← hf, ← hg, mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ z))]

theorem arithmetic_field_mem_slashFixed (N : ℕ) [NeZero N] :
    (x1FunctionField N).toSubfield ≤
      ((slashFixed (Gamma1 N)).map tower.subtype).comap ambientMap := by
  let S := ((slashFixed (Gamma1 N)).map tower.subtype).comap ambientMap
  let F : IntermediateField ℚ (LaurentSeries ℚ) :=
    { S with
      algebraMap_mem' := fun q ↦ by
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem S q }
  have inc : x1FunctionField N ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro r ⟨k, f, g, a, b, ha, hb, _, rfl⟩
    obtain ⟨i,hi,he⟩ := ratio_generator f g ha hb
    refine ⟨i.value, ?_, he⟩
    intro γ hγ
    rw [modularSlash_value]
    apply TowerGenerator.value_eq_of_function_eq (i.slash γ) i
    rw [TowerGenerator.slash_f, hi]
    exact ratio_slash f g γ hγ
  exact inc

/-- The arithmetic function field of the upstream X₁(N) embeds in the subfield
fixed by its level group, with its prescribed width-one Fourier expansion. -/
def towerEmbedding (N : ℕ) [NeZero N] : x1FunctionField N →+* slashFixed (Gamma1 N) :=
  let E := ambientMap.comp (x1FunctionField N).toSubfield.subtype
  let T := E.codRestrict tower fun x ↦ by
    obtain ⟨u, _, eqn⟩ := arithmetic_field_mem_slashFixed N x.property
    exact eqn ▸ u.property
  T.codRestrict _ fun x ↦ by
    obtain ⟨u, h, eqn⟩ := arithmetic_field_mem_slashFixed N x.property
    have e : u = T x := Subtype.ext eqn
    exact e ▸ h

theorem towerEmbedding_val (N : ℕ) [NeZero N] (x : x1FunctionField N) :
    (towerEmbedding N x).val.val = laurentAt one_pos (FourierBaseChange.coefficients ℂ x.val) := rfl

theorem towerEmbedding_galois (N : ℕ) [NeZero N] (x : x1FunctionField N) (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ (towerEmbedding N x).val.val = (towerEmbedding N x).val.val := by
  rw [towerEmbedding_val, laurentAt_galois, FourierGalois.act_rational]

theorem towerEmbedding_fixed (N : ℕ) [NeZero N] (x : x1FunctionField N)
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
    towerGalois σ (towerEmbedding N x).val = (towerEmbedding N x).val := by
  apply Subtype.ext
  rw [towerGalois_val]
  exact towerEmbedding_galois N x _

theorem towerEmbedding_of_level_dvd {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (x : x1FunctionField M) :
    (towerEmbedding N (IntermediateField.inclusion (x1FunctionFieldC_le_of_dvd ℚ h) x)).val =
      (towerEmbedding M x).val := by
  apply Subtype.ext
  exact (towerEmbedding_val N _).trans
    ((congrArg ambientMap (IntermediateField.coe_inclusion (x1FunctionFieldC_le_of_dvd ℚ h) x)).trans
      (towerEmbedding_val M x).symm)

theorem pattern_zero_of_square (N : ℕ) [NeZero N] (f : (x1FunctionField N)ˣ) (y : tower)
    (sq : y^2 = (towerEmbedding N f.val).val) : pattern N 2 (Additive.ofMul f) = 0 :=
  pattern_zero_of_tower_square N f y
    ((congrArg (fun t : tower ↦ t.val) sq).trans (towerEmbedding_val N f.val))

end OggCES.J1.Fourier

