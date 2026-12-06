import OggCES.ParabolicNormBranches
import OggCES.ParabolicPowerClass
import OggCES.BadHeckeDivisor

/-! # The rational field norm for descent of a supported power class -/

noncomputable section
namespace OggCES.J0.ParabolicNorm
open CongruenceFourier CubicCharacter IntegralFourier CongruenceSubgroup FourierDivisor LargePrime
open scoped MatrixGroups
variable {M r : ℕ} (hm : 0 < M) (hr : r.Prime)
local notation "high" => (Nat.mul_pos hr.pos hm)
local notation "A" => GlobalTate.field ℚ M hm.ne'
local notation "B" => GlobalTate.field ℚ (r*M) (Nat.mul_ne_zero hr.ne_zero hm.ne')
local notation "inc" => Degeneracy.inclusion hm.ne' (Nat.mul_ne_zero hr.ne_zero hm.ne') hr.ne_zero (dvd_refl (r*M))

/-- Norm along z ↦ rz, on units of the two rational function fields. -/
def fieldNorm : Functions (r*M) →+ Functions M :=
  letI := (inc).toAlgebra
  (Units.map ((Degeneracy.fourierEquiv hm.ne').symm.toMonoidHom.comp
    ((Algebra.norm A).comp (Degeneracy.fourierEquiv (high).ne').toMonoidHom))).toAdditive

theorem fieldNorm_divisor (f : Functions (r*M)) :
    letI : Fact r.Prime := ⟨hr⟩
    openDivisor hm.ne' (fieldNorm hm hr f) = BadHecke.pushDivisor (r := r) hm (openDivisor (high).ne' f) := by
  let _ : Fact r.Prime := ⟨hr⟩
  apply BadHecke.norm_open hm
  let := (inc).toAlgebra
  exact (Degeneracy.fourierEquiv hm.ne').apply_symm_apply _

def indexAt (M r : ℕ) : ℕ := if r ∣ M then r else r+1

theorem degree_dilation :
    letI := (inc).toAlgebra
    Module.finrank A B = indexAt M r := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : NeZero M := ⟨hm.ne'⟩
  rw [BadHecke.equal_degrees hm]
  by_cases bad : r ∣ M
  · exact (BadHecke.relative_field_degree hm bad).trans (if_pos bad).symm
  · exact (ModularEquation.relative_field_degree hm (hr.coprime_iff_not_dvd.mpr bad)).trans (if_neg bad).symm

private theorem class_of_branches {ℓ : ℕ} (f : Functions (r*M)) {I : Type} [Fintype I] (rep : I → SL(2,ℤ))
    (mem : ∀ i, rep i ∈ Gamma0 M) (inj : Function.Injective (fun i ↦ branch hm hr.pos (rep i)))
    (size : Fintype.card I = indexAt M r)
    (fixed : ∀ g ∈ Gamma0 M, (↑(Units.map (modularSlash g).toMonoidHom (dividedUnit hr.pos f)) : Units.ModPow tower ℓ) =
      dividedUnit hr.pos f) :
    (↑(Units.map (fieldEmbedding M).toMonoidHom (fieldNorm hm hr f).toMul) : Units.ModPow tower ℓ) =
      (↑(dividedUnit hr.pos f) : Units.ModPow tower ℓ)^(indexAt M r) := by
  classical
  let := (inc).toAlgebra
  let : FiniteDimensional A B := (Degeneracy.finite_separable hm.ne' (high).ne' hr.ne_zero (dvd_refl (r*M))).1
  let : Algebra.IsSeparable A B := (Degeneracy.finite_separable hm.ne' (high).ne' hr.ne_zero (dvd_refl (r*M))).2
  let x := Degeneracy.fourierEquiv (high).ne' f.toMul.val
  have prod := HeckeBranches.norm_product (K:=A) (L:=B) (embed hm) (fun i ↦ branch hm hr.pos (rep i))
    (fun i ↦ branch_restrict hm hr.pos (mem i)) inj (size.trans (degree_dilation hm hr).symm) x
  let factors (i : I) := Units.map (modularSlash (rep i)).toMonoidHom (dividedUnit hr.pos f)
  have lift : Units.map (fieldEmbedding M).toMonoidHom (fieldNorm hm hr f).toMul = ∏ i, factors i := by
    apply Units.ext
    calc
      _ = embed hm (Algebra.norm A x) := rfl
      _ = ∏ i, branch hm hr.pos (rep i) x := prod
      _ = ∏ i, (factors i).val := Finset.prod_congr rfl fun i _ ↦ by
        change modularSlash (rep i) (towerDivide hr.pos (fieldEmbedding _ ((Degeneracy.fourierEquiv (high).ne').symm ((Degeneracy.fourierEquiv (high).ne') _)))) = _
        rw [RingEquiv.symm_apply_apply]
        rfl
      _ = (∏ i, factors i).val := (map_prod (Units.coeHom tower) factors Finset.univ).symm
  let π := QuotientGroup.mk' (powMonoidHom ℓ : towerˣ →* towerˣ).range
  change π _ = _
  rw [lift,map_prod]
  calc
    _ = ∏ _ : I, (↑(dividedUnit hr.pos f) : Units.ModPow tower ℓ) :=
      Finset.prod_congr rfl fun i _ ↦ fixed (rep i) (mem i)
    _ = _ := by simp [size]

/-- The norm class in the actual congruence-function tower is the power
of the divided source class given by the degree of the projection. -/
theorem norm_class {ℓ : ℕ} [Fact ℓ.Prime] (f : Functions (r*M))
    (divisor : Allowed (openDivisor (high).ne') ℓ f)
    (support : ∀ m > 0, ¬r ∣ m → PadicDisc.rationalFourierPattern ℓ (r*M) f m = 0) :
    (↑(Units.map (fieldEmbedding M).toMonoidHom (fieldNorm hm hr f).toMul) : Units.ModPow tower ℓ) =
      (↑(dividedUnit hr.pos f) : Units.ModPow tower ℓ)^(indexAt M r) := by
  let _ : Fact r.Prime := ⟨hr⟩
  have fixed := supported_class hm hr f divisor support
  by_cases bad : r ∣ M
  · exact class_of_branches hm hr f (translated (r:=r)) (translated_mem M) (translated_injective hm hr.pos)
      (by simp [indexAt,bad]) fixed
  · let cop := hr.coprime_iff_not_dvd.mpr bad
    exact class_of_branches hm hr f (representative cop) (representative_mem cop) (good_injective hm cop)
      (by simp [indexAt,bad]) fixed

end OggCES.J0.ParabolicNorm
