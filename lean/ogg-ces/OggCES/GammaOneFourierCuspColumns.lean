import OggCES.GammaOneFourierCuspGalois
import OggCES.PrimePowerTowerGalois

/-! # Primitive columns for the geometric Fourier cusps of X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier OggCES.J1.GoodHecke ModularGroup
open scoped MatrixGroups
attribute [local instance] Gamma_normal
variable {N : ℕ} [NeZero N]
local notation "F" => x1FunctionFieldBar N

private theorem cusp_eq_of_expansions {g h : SL(2,ℤ)}
    (eqn : ∀ x : F, cuspExpansion N g x = cuspExpansion N h x) :
    fourierCuspPlace N g = fourierCuspPlace N h := by
  apply Place.ext
  ext x
  rw [mem_fourierCuspPlace,mem_fourierCuspPlace,eqn]

theorem fourierCuspPlace_left (g a : SL(2,ℤ)) (mem : a ∈ Gamma1 N) :
    fourierCuspPlace N (a*g) = fourierCuspPlace N g := by
  apply cusp_eq_of_expansions
  intro x
  change (modularSlash (a*g) (geometricEmbedding N x).val).val = _
  rw [modularSlash_mul,(geometricEmbedding N x).property a mem]
  rfl

theorem fourierCuspPlace_neg (g : SL(2,ℤ)) : fourierCuspPlace N (-g) = fourierCuspPlace N g := by
  apply cusp_eq_of_expansions
  intro x
  change (modularSlash (-g) (geometricEmbedding N x).val).val = _
  rw [← neg_one_mul g,modularSlash_mul,modularSlash_negative_identity]
  rfl

theorem fourierCuspPlace_translation (g : SL(2,ℤ)) (k : ℤ) :
    fourierCuspPlace N (g*T^k) = fourierCuspPlace N g := by
  apply Place.ext
  ext x
  rw [mem_fourierCuspPlace,mem_fourierCuspPlace]
  let y := modularSlash g (geometricEmbedding N x).val
  change 0 ≤ (modularSlash (g*T^k) (geometricEmbedding N x).val).val.order ↔ 0 ≤ y.val.order
  rw [modularSlash_mul,modularSlash_parabolic]
  change 0 ≤ (twist (integralCharacter k).val y.val).order ↔ 0 ≤ y.val.order
  rw [← HahnSeries.zero_le_orderTop_iff,← HahnSeries.zero_le_orderTop_iff,
    HahnSeries.le_orderTop_iff_forall,HahnSeries.le_orderTop_iff_forall]
  exact forall_congr' fun q ↦ forall_congr' fun _ ↦ by simp [twist_coeff]

theorem fourierCuspPlace_congr {g h : SL(2,ℤ)} (eqn : reduceSL N g = reduceSL N h) :
    fourierCuspPlace N g = fourierCuspPlace N h := by
  apply cusp_eq_of_expansions
  intro x
  let n : ℕ+ := ⟨N,NeZero.pos N⟩
  have fixed : (geometricEmbedding N x).val ∈ principalFixed n := by
    intro a ha
    obtain ⟨b,_,c,d⟩ := Gamma_mem.mp ha
    exact (geometricEmbedding N x).property a ((Gamma1_mem N a).mpr ⟨b,d,c⟩)
  exact congrArg Subtype.val (modularSlash_eq_of_coset fixed ((matrix_class_iff n g h).mpr eqn))

private theorem exists_translation_of_column (A B : SL(2,ZMod N)) (col : ∀ i, A i 0 = B i 0) :
    ∃ k : ℤ, A * reduceSL N (T^k) = B := by
  let M := A⁻¹*B
  have first (i : Fin 2) : M i 0 = (1 : SL(2,ZMod N)) i 0 := by
    have eqn : (A⁻¹*B) i 0 = (A⁻¹*A) i 0 := by
      simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,← col]
    simpa only [inv_mul_cancel] using eqn
  have a : M 0 0 = 1 := first 0
  have c : M 1 0 = 0 := first 1
  have det := (Matrix.det_fin_two M.val).symm.trans M.property
  have d : M 1 1 = 1 := by simpa only [a,c,one_mul,mul_zero,sub_zero] using det
  let k : ℤ := (M 0 1).val
  have mk : M = reduceSL N (T^k) := by
    apply Subtype.ext
    ext i j
    change M i j = (((T^k : SL(2,ℤ)) i j : ℤ) : ZMod N)
    rw [coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [a,c,d,k]
  refine ⟨k,?_⟩
  rw [← mk]
  exact mul_inv_cancel_left A B

/-- Geometric cusp places only depend on the first column modulo the level. -/
theorem fourierCuspPlace_of_column {g h : SL(2,ℤ)}
    (upper : (g 0 0 : ZMod N) = h 0 0) (lower : (g 1 0 : ZMod N) = h 1 0) :
    fourierCuspPlace N g = fourierCuspPlace N h := by
  obtain ⟨k,eqn⟩ := exists_translation_of_column (reduceSL N g) (reduceSL N h)
    (fun i ↦ by fin_cases i; exact upper; exact lower)
  rw [← map_mul] at eqn
  exact (fourierCuspPlace_translation g k).symm.trans (fourierCuspPlace_congr eqn)

end OggCES.J1.Cuspidal

