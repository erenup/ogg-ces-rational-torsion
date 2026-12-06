module
public import OggCES.TowerDivideCoordinate

/-! Actual modular data after the lower-level change of coordinates in
supported-pattern descent. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open CongruenceSubgroup
open scoped MatrixGroups

theorem divideHahn_galois {r : ℕ} (hr : 0 < r) (σ : ℂ ≃+* ℂ) (x : PuiseuxAmbient) :
    coefficientEquiv σ (divideHahn hr x) = divideHahn hr (coefficientEquiv σ x) := by
  have rn : (r:ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  ext q
  obtain ⟨p,rfl⟩ : ∃ p : ℚ, p/r=q := ⟨q*r,by field_simp⟩
  change σ ((divideHahn hr x).coeff (p/r)) = _
  rw [divideHahn_coeff,divideHahn_coeff]
  rfl

/-- The element x(z/r) and its Kummer root in the integral parabolic
translation quotient, with the descent subgroup and coefficient action
calculated on the same Fourier tower. -/
theorem supported_parabolic_data_of_criteria {M ℓ r : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hm : 0 < M) (hr : 0 < r) (a : IntegralFourier.jField (r*M)) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible (Nat.mul_pos hr hm).ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (PadicDisc.fourierUnit ℓ a nz)) m = 0) :
    let x := towerDivide hr (rationalFixedEmbedding (r*M) a).val
    x ∈ slashFixed (descentSubgroup M r) ∧
    (∀ σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants,
      coefficientEquiv (complexLift σ).toRingEquiv x.val = x.val) ∧
    ∃ b : tower, b^ℓ = modularGroupAction ModularGroup.T x / x := by
  let N := r*M
  let hn := Nat.mul_pos hr hm
  let t := (rationalFixedEmbedding N a).val
  have fixed := ((gammaZero_rational_fixed hn t).2 ⟨a,rfl⟩).2
  refine ⟨towerDivide_mem_descent hr (rationalFixedEmbedding N a).property,fun σ ↦ ?_,?_⟩
  · change coefficientEquiv _ (divideHahn hr t.val) = _
    rw [divideHahn_galois,fixed σ]
    rfl
  · obtain ⟨y,eqn⟩ := PadicDisc.translated_tower_root_of_criteria crit hn hr a nz divisor supported
    exact translated_root_to_parabolic hr eqn

theorem supported_parabolic_data (cdt : TraceCongruence.IntegerCDT) {M ℓ r : ℕ} [Fact ℓ.Prime]
    (hm : 0 < M) (hr : 0 < r) (a : IntegralFourier.jField (r*M)) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible (Nat.mul_pos hr hm).ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (PadicDisc.fourierUnit ℓ a nz)) m = 0) :
    let x := towerDivide hr (rationalFixedEmbedding (r*M) a).val
    x ∈ slashFixed (descentSubgroup M r) ∧
    (∀ σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants,
      coefficientEquiv (complexLift σ).toRingEquiv x.val = x.val) ∧
    ∃ b : tower, b^ℓ = modularGroupAction ModularGroup.T x / x :=
  supported_parabolic_data_of_criteria (.ofIntegerCDT ℓ cdt) hm hr a nz divisor supported

end OggCES.J0.CongruenceFourier
