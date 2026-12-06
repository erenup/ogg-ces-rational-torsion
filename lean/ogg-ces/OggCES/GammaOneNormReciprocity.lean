import OggCES.GammaOneNormCosets
import OggCES.GammaOneDilationQuotient
import OggCES.GammaOneDilationPullback
import OggCES.FullTowerReciprocity

/-! # The rationality of the Γ₁ degeneracy norm -/

noncomputable section
namespace OggCES.J1.Dilation

open CongruenceSubgroup ModularCurve OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open scoped MatrixGroups

private def detRepresentative {n M : ℕ} (hn : 0 < n) (lev : M ∣ n) (d : (ZMod n)ˣ)
    (g : Gamma1 M) : Gamma1 M :=
  ⟨(exists_determinant_lift hn.ne' d g.val).choose,
    (determinant_gammaOne lev (exists_determinant_lift hn.ne' d g.val).choose_spec).mp g.property⟩

private theorem detRepresentative_rel {n M : ℕ} (hn : 0 < n) (lev : M ∣ n) (d : (ZMod n)ˣ)
    (g : Gamma1 M) : determinantConjugate d g.val (detRepresentative hn lev d g).val :=
  (exists_determinant_lift hn.ne' d g.val).choose_spec

/-- The cyclotomic determinant permutes the cosets in the norm product. -/
def determinantCosetPerm {p M n : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    (hn : 0 < n) (lev : p*M ∣ n) (d : (ZMod n)ˣ) : Equiv.Perm (ShiftCosets p M) := by
  let _ := shiftCosetsFintype hp hm level
  let base : M ∣ n := (dvd_mul_left M p).trans lev
  let perm (q : ShiftCosets p M) : ShiftCosets p M := (detRepresentative hn base d q.out : Gamma1 M)
  apply Equiv.ofBijective perm
  apply Function.Injective.bijective_of_finite
  intro a b eqn
  have eqRep : ((detRepresentative hn base d a.out : Gamma1 M) : ShiftCosets p M) =
      (detRepresentative hn base d b.out : Gamma1 M) := eqn
  have rel := (detRepresentative_rel hn base d a.out).inv.mul (detRepresentative_rel hn base d b.out)
  have image := (QuotientGroup.eq (s := (shiftedGammaOne p M).subgroupOf (Gamma1 M))).mp eqRep
  have pre : a.out⁻¹*b.out ∈ (shiftedGammaOne p M).subgroupOf (Gamma1 M) :=
    (determinant_shifted hp lev rel).mpr image
  exact (Quotient.out_eq a).symm.trans ((QuotientGroup.eq.mpr pre).trans (Quotient.out_eq b))

theorem cosetNorm_galois {p M : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    {x : tower} (hx : x ∈ slashFixed (shiftedGammaOne p M))
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (fixed : towerGalois σ x = x) :
    towerGalois σ (cosetNorm hp hm level x) = cosetNorm hp hm level x := by
  let _ := shiftCosetsFintype hp hm level
  let n : ℕ+ := ⟨p*M,Nat.mul_pos hp hm⟩
  let d := levelDeterminant n σ
  let base : M ∣ n.val := dvd_mul_left M p
  let perm := determinantCosetPerm hp hm level n.property (dvd_refl (p*M)) d
  have principal : x ∈ principalFixed n := fun g hg ↦ hx g (principal_le_shifted hp hg)
  have branch (q : ShiftCosets p M) : towerGalois σ (normBranch q x) = normBranch (perm q) x := by
    let h := detRepresentative n.property base d q.out
    change towerGalois σ (modularSlash q.out.val⁻¹ x) = normBranch (h : ShiftCosets p M) x
    rw [normBranch_mk hx, full_reciprocity_at_level σ (detRepresentative_rel n.property base d q.out).inv principal,fixed]
  rw [cosetNorm_apply,map_prod]
  simp only [branch]
  exact Equiv.prod_comp perm (fun q : ShiftCosets p M ↦ normBranch q x)

/-- The norm on arithmetic functions is the product of the p² conjugates of
the divided function. It takes values in the actual rational lower-level field. -/
def degeneracyNorm {p M : ℕ} [NeZero M] [NeZero (p*M)] (hp : 0 < p) (level : p ∣ M) :
    x1FunctionField (p*M) →* x1FunctionField M := by
  let hm := NeZero.pos M
  let embedding := (slashFixed (Gamma1 (p*M))).subtype.comp (towerEmbedding (p*M))
  let divide := (towerDivide hp).comp embedding
  let prod := (cosetNorm hp hm level).comp divide.toMonoidHom
  let lower : x1FunctionField (p*M) →* rationalFixedField M := {
    toFun := fun f ↦ ⟨prod f,by
      have inv := divided_shifted_invariant hp (towerEmbedding (p*M) f).property
      apply (mem_rationalFixedField M _).mpr
      refine ⟨cosetNorm_fixed hp hm level inv, fun σ ↦ cosetNorm_galois hp hm level inv σ ?_⟩
      apply Subtype.ext
      rw [towerGalois_val]
      exact (DyadicCharacter.RationalTower.divide hp (x := embedding f) (towerEmbedding_galois (p*M) f)) _⟩
    map_one' := Subtype.ext (map_one prod)
    map_mul' f g := Subtype.ext (map_mul prod f g) }
  exact (arithmeticTowerEquiv M).symm.toMonoidHom.comp lower

theorem degeneracyNorm_tower {p M : ℕ} [NeZero M] [NeZero (p*M)] (hp : 0 < p) (level : p ∣ M)
    (f : x1FunctionField (p*M)) :
    (towerEmbedding M (degeneracyNorm hp level f)).val =
      cosetNorm hp (NeZero.pos M) level (towerDivide hp (towerEmbedding (p*M) f).val) := by
  change ((arithmeticTowerEquiv M) ((arithmeticTowerEquiv M).symm _)).val = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- The norm of a pullback is the p²-th power in the lower-level field. -/
theorem degeneracyNorm_dilationPull {p M : ℕ} [NeZero M] [NeZero (p*M)] (hp : 0 < p) (level : p ∣ M)
    (f : x1FunctionField M) : degeneracyNorm hp level (dilationPull hp f) = f^(p^2) := by
  apply (towerEmbedding M).injective
  apply Subtype.ext
  rw [degeneracyNorm_tower,divide_dilationPull,cosetNorm_of_fixed hp (NeZero.pos M) level
    (towerEmbedding M f).property,map_pow]
  rfl

end OggCES.J1.Dilation

