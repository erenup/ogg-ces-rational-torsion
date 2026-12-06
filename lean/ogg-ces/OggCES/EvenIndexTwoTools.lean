import OggCES.EvenTowerRational

/-! # Tools for the descent of index two (paper, Lemma idx2)

* `Γ' = Γ₀(L') ∩ Γ⁰(2)` for even `L'`: it contains `T²`, is normalized by `T`, and together
  with `T` it generates `Γ₀(L')`.
* Rational coefficients pass through `z ↦ z/r` and `z ↦ rz`.
* Square roots of eigenfunctions with two-power multipliers are eigenfunctions. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier CubicDescent DyadicCohomology
  IntegralFourier FourierDivisor
open scoped MatrixGroups

/-! ### The group `Γ₀(L') ∩ Γ⁰(2)` -/

theorem T_sq_mem (L' : ℕ) : (T^(2:ℤ) : SL(2,ℤ)) ∈ descentSubgroup L' 2 := by
  have := (doubleShift L' 1).property
  simpa [doubleShift] using this

private theorem entries_T_conj (g : SL(2,ℤ)) :
    ((T * g * T⁻¹ : SL(2,ℤ)) 1 0 = g 1 0) ∧
      ((T * g * T⁻¹ : SL(2,ℤ)) 0 1 = g 0 1 + g 1 1 - g 0 0 - g 1 0) := by
  have mat : g.val = !![g 0 0, g 0 1; g 1 0, g 1 1] := g.val.eta_fin_two
  constructor
  · change (T.val * g.val * (T⁻¹ : SL(2,ℤ)).val : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
    rw [ModularGroup.coe_T, ModularGroup.coe_T_inv, mat]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · change (T.val * g.val * (T⁻¹ : SL(2,ℤ)).val : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = _
    rw [ModularGroup.coe_T, ModularGroup.coe_T_inv, mat]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem conj_T_mem {L' : ℕ} (ev : 2 ∣ L') {g : SL(2,ℤ)} (hg : g ∈ descentSubgroup L' 2) :
    T * g * T⁻¹ ∈ descentSubgroup L' 2 := by
  obtain ⟨h0, h1⟩ := hg
  obtain ⟨e10, e01⟩ := entries_T_conj g
  have c : (L' : ℤ) ∣ g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp h0)
  refine ⟨Gamma0_mem.mpr ?_, ?_⟩
  · rw [e10]; exact Gamma0_mem.mp h0
  · change (((T * g * T⁻¹ : SL(2,ℤ)) 0 1 : ℤ) : ZMod 2) = 0
    rw [e01]
    have det := congrArg (Int.cast (R := ZMod 2)) ((det_fin_two g.val).symm.trans g.property)
    have b0 : (g 0 1 : ZMod 2) = 0 := h1
    have c0 : (g 1 0 : ZMod 2) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact (show (2:ℤ) ∣ L' by exact_mod_cast ev).trans c
    push_cast at det ⊢
    rw [b0, c0] at det ⊢
    have ad : (g 0 0 : ZMod 2) * (g 1 1 : ZMod 2) = 1 := by simpa using det
    have := (by decide : ∀ a d : ZMod 2, a * d = 1 → 0 + d - a - 0 = 0) _ _ ad
    exact this

theorem conj_T_inv_mem {L' : ℕ} (ev : 2 ∣ L') {g : SL(2,ℤ)} (hg : g ∈ descentSubgroup L' 2) :
    T⁻¹ * g * T ∈ descentSubgroup L' 2 := by
  have this : T⁻¹ * g * T = (T^(2:ℤ))⁻¹ * (T * g * T⁻¹) * T^(2:ℤ) := by group
  rw [this]
  exact (descentSubgroup L' 2).mul_mem ((descentSubgroup L' 2).mul_mem
    ((descentSubgroup L' 2).inv_mem (T_sq_mem L')) (conj_T_mem ev hg)) (T_sq_mem L')

theorem gammaZero_split {L' : ℕ} (ev : 2 ∣ L') {g : SL(2,ℤ)} (hg : g ∈ Gamma0 L') :
    g ∈ descentSubgroup L' 2 ∨ g * T⁻¹ ∈ descentSubgroup L' 2 := by
  have c : (L' : ℤ) ∣ g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  have c0 : (g 1 0 : ZMod 2) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact (show (2:ℤ) ∣ L' by exact_mod_cast ev).trans c
  have det := congrArg (Int.cast (R := ZMod 2)) ((det_fin_two g.val).symm.trans g.property)
  push_cast at det
  rw [c0] at det
  have ad : (g 0 0 : ZMod 2) * (g 1 1 : ZMod 2) = 1 := by simpa using det
  have a1 : (g 0 0 : ZMod 2) = 1 := (by decide : ∀ a d : ZMod 2, a * d = 1 → a = 1) _ _ ad
  by_cases hb : (g 0 1 : ZMod 2) = 0
  · exact Or.inl ⟨hg, hb⟩
  · right
    refine ⟨(Gamma0 L').mul_mem hg ((Gamma0 L').inv_mem (translation L').property), ?_⟩
    change (((g * T⁻¹ : SL(2,ℤ)) 0 1 : ℤ) : ZMod 2) = 0
    have mat : g.val = !![g 0 0, g 0 1; g 1 0, g 1 1] := g.val.eta_fin_two
    have e : (g * T⁻¹ : SL(2,ℤ)) 0 1 = g 0 1 - g 0 0 := by
      change (g.val * (T⁻¹ : SL(2,ℤ)).val) 0 1 = _
      rw [mat, ModularGroup.coe_T_inv]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [e]
    push_cast
    rw [a1]
    have hb1 : (g 0 1 : ZMod 2) = 1 := by
      have := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hb
      exact this
    rw [hb1]
    decide

/-! ### Rational coefficients under `z ↦ z/r` and `z ↦ rz` -/

theorem divideHahn_map {r : ℕ} (hr : 0 < r) (σ : ℂ ≃+* ℂ) (x : PuiseuxAmbient) :
    coefficientEquiv σ (divideHahn hr x) = divideHahn hr (coefficientEquiv σ x) := by
  ext b
  have hb : b = (b * r) / r := by field_simp [show (r:ℚ) ≠ 0 by exact_mod_cast hr.ne']
  rw [coefficientEquiv_coeff, hb, divideHahn_coeff, divideHahn_coeff, coefficientEquiv_coeff]

theorem divideHahn_injective {r : ℕ} (hr : 0 < r) : Function.Injective (divideHahn hr) := by
  intro x y h
  ext a
  have := congrArg (fun z : PuiseuxAmbient ↦ z.coeff (a / r)) h
  simpa only [divideHahn_coeff] using this

theorem RationalTower.divide {r : ℕ} (hr : 0 < r) {x : tower} (hx : RationalTower x) :
    RationalTower (towerDivide hr x) := by
  intro σ
  change coefficientEquiv σ (divideHahn hr x.val) = divideHahn hr x.val
  rw [divideHahn_map, hx σ]

theorem RationalTower.multiply {r : ℕ} (hr : 0 < r) {x : tower} (hx : RationalTower x) :
    RationalTower (towerMultiply hr x) := by
  intro σ
  apply divideHahn_injective hr
  rw [← divideHahn_map]
  change coefficientEquiv σ (towerDivide hr (towerMultiply hr x)).val = (towerDivide hr (towerMultiply hr x)).val
  rw [towerDivide_multiply]
  exact hx σ

theorem etaTwistedFunction_rational {N : ℕ} (np : 0 < N) (f : Functions N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) : RationalTower (etaTwistedFunction np f c w) := by
  intro σ
  change coefficientEquiv σ ((fieldEmbedding N f.toMul.val).val * (etaTwistGenerator np c w).value.val) = _
  rw [map_mul, fieldEmbedding_rational np, etaTwistGenerator_fixed]
  rfl

/-! ### Square roots of eigenfunctions -/

theorem towerMu_sign : (towerMu muSign).val = -1 := by
  apply Subtype.ext
  rw [towerMu_expansion]
  change HahnSeries.C (-1 : ℂ) = -1
  rw [map_neg, map_one]

theorem slashEigen_of_sq {H : Subgroup SL(2,ℤ)} {s : tower} (ns : s ≠ 0) {ψ : H →* Mu}
    (h : SlashEigen H (s^2) ψ) : ∃ φ : H →* Mu, SlashEigen H s φ := by
  apply slashEigen_exists ns
  intro g
  obtain ⟨b, hb⟩ := mu_has_roots (ψ g) 2 (by decide)
  have e : (modularSlash g.val s)^2 = ((towerMu b).val * s)^2 := by
    rw [← map_pow, h g, ← hb, map_pow, Units.val_pow_eq_pow_val, mul_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e1 | e1
  · exact ⟨b, e1⟩
  · refine ⟨muSign * b, ?_⟩
    rw [e1, map_mul, Units.val_mul, towerMu_sign]
    ring

end OggCES.J0.DyadicCharacter
