import OggCES.GammaOneNormReciprocity
import OggCES.TowerInteriorValuations

/-! # Interior orders of the rational degeneracy norm on X₁ -/

noncomputable section

namespace OggCES.J1.Dilation

open UpperHalfPlane CongruenceSubgroup ModularCurve OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open scoped MatrixGroups

/-- Order of the meromorphic pullback of a rational modular function to the upper half-plane. -/
def interiorOrder (N : ℕ) [NeZero N] (f : x1FunctionField N) (z : ℍ) : ℤ :=
  -WithZero.log (towerValuation z (towerEmbedding N f).val)

/-- The order condition on the upper half-plane in the definition of the paper's group A. -/
def InteriorOrdersDivisible (N n : ℕ) [NeZero N] (f : x1FunctionField N) : Prop :=
  ∀ z : ℍ, (n : ℤ) ∣ interiorOrder N f z

theorem interiorOrder_zpow (N : ℕ) [NeZero N] (f : x1FunctionField N) (e : ℤ) (z : ℍ) :
    interiorOrder N (f ^ e) z = e * interiorOrder N f z := by
  unfold interiorOrder
  change -WithZero.log (towerValuation z (((slashFixed (Gamma1 N)).subtype.comp
    (towerEmbedding N)) (f^e))) = _
  rw [map_zpow₀, map_zpow₀, WithZero.log_zpow, zsmul_eq_mul, mul_neg]
  rfl

theorem interiorOrder_dilationPull {r M : ℕ} [NeZero M] [NeZero (r*M)] (hr : 0 < r)
    (f : x1FunctionField M) (z : ℍ) :
    interiorOrder (r*M) (dilationPull hr f) z = interiorOrder M f (dilatePoint r hr z) := by
  unfold interiorOrder
  rw [dilationPull_tower]
  have eqn := towerValuation_divide hr (towerMultiply hr (towerEmbedding M f).val) (dilatePoint r hr z)
  rw [towerDivide_multiply, divide_dilatePoint] at eqn
  rw [eqn]

private theorem neg_log_prod {ι : Type*} (s : Finset ι) (F : ι → WithZero (Multiplicative ℤ))
    (nz : ∀ i, F i ≠ 0) :
    -WithZero.log (∏ i ∈ s, F i) = ∑ i ∈ s, -WithZero.log (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, WithZero.log_mul (nz i)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ nz j), neg_add, ih]

/-- The order of the norm at z is the sum over the p² cosets, with multiplicities. -/
theorem interiorOrder_degeneracyNorm {p M : ℕ} [NeZero M] [NeZero (p*M)] (hp : 0 < p)
    (level : p ∣ M) (f : x1FunctionField (p*M)) (hf : f ≠ 0) (z : ℍ) :
    let _ := shiftCosetsFintype hp (NeZero.pos M) level
    interiorOrder M (degeneracyNorm hp level f) z =
      ∑ q : ShiftCosets p M, interiorOrder (p*M) f (dividePoint hp (q.out.val⁻¹ • z)) := by
  classical
  let _ := shiftCosetsFintype hp (NeZero.pos M) level
  let x := towerDivide hp (towerEmbedding (p*M) f).val
  have nx : x ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero ((slashFixed (Gamma1 (p*M))).subtype.comp
    (towerEmbedding (p*M)))).mpr hf)
  unfold interiorOrder
  rw [degeneracyNorm_tower, cosetNorm_apply, map_prod, neg_log_prod _ _
    (fun q ↦ (map_ne_zero _).mpr ((map_ne_zero (normBranch q)).mpr nx))]
  apply Finset.sum_congr rfl
  intro q _
  change -WithZero.log (towerValuation z (modularSlash q.out.val⁻¹ x)) = _
  rw [towerValuation_slash, show x = _ from rfl, towerValuation_divide]

theorem degeneracyNorm_preserves_interior_orders {p M n : ℕ} [NeZero M] [NeZero (p*M)]
    (hp : 0 < p) (level : p ∣ M) {f : x1FunctionField (p*M)} (hf : f ≠ 0)
    (orders : InteriorOrdersDivisible (p*M) n f) (e : ℤ) :
    InteriorOrdersDivisible M n ((degeneracyNorm hp level f)^e) := by
  let _ := shiftCosetsFintype hp (NeZero.pos M) level
  intro z
  rw [interiorOrder_zpow, interiorOrder_degeneracyNorm hp level f hf]
  exact dvd_mul_of_dvd_right (Finset.dvd_sum fun q _ ↦ orders _) _

end OggCES.J1.Dilation
