import OggCES.DyadicSupportedTwistRoot
import OggCES.DyadicEvenEigenfunction

/-! # A common dyadic exponent and interior orders of the lower eigenfunction -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceFourier CongruenceSubgroup CubicCharacter CubicDescent
  DyadicCharacter IntegralFourier UpperHalfPlane WithZero
open scoped MatrixGroups

/-- The level of the eigenfunction gives a single power of two killing every
multiplier. This uses the actual principal level on which the function is invariant. -/
theorem dyadic_eigen_power_fixed {M : ℕ} {v : tower} (nv : v ≠ 0)
    (θ : Gamma0 M →* Mu)
    (law : ∀ g : Gamma0 M, modularGroupAction g.val v = (towerMu (θ g)).val * v) :
    ∃ j : ℕ, v^(2^j) ∈ slashFixed (Gamma0 M) := by
  obtain ⟨m, hm⟩ := exists_principal_fixed v
  let : NeZero (m : ℕ) := ⟨m.property.ne'⟩
  let d := Nat.card (SL(2, ZMod (m : ℕ)))
  have dp : 0 < d := Nat.card_pos
  have inj : Function.Injective towerMu := fun _ _ e ↦
    principalMu_injective 1 (Units.ext (Subtype.ext (congrArg Units.val e)))
  have kill (g : Gamma0 M) : θ g ^ d = 1 := by
    have mem : (g^d).val ∈ Gamma m := by
      apply Gamma_mem'.mpr
      change reduceOn M (m : ℕ) (g^d) = 1
      rw [map_pow]
      exact pow_card_eq_one'
    have hf : modularGroupAction (g^d).val v = v := hm _ ((Gamma m).inv_mem mem)
    have h := law (g^d)
    rw [hf, map_pow] at h
    apply inj
    apply Units.ext
    apply mul_right_cancel₀ nv
    simpa only [map_one, Units.val_one, one_mul] using h.symm
  obtain ⟨j, m', odd, fact⟩ := Nat.exists_eq_two_pow_mul_odd dp.ne'
  have uniform (g : Gamma0 M) : θ g ^ (2^j) = 1 := by
    apply (mu_is_two_group.powEquiv odd.coprime_two_left).injective
    simpa only [IsPGroup.powEquiv_apply, one_pow, ← pow_mul, ← fact] using kill g
  refine ⟨j, ?_⟩
  intro a ha
  let g : Gamma0 M := (⟨a, ha⟩ : Gamma0 M)⁻¹
  have hv : modularSlash a v = (towerMu (θ g)).val * v := by
    simpa only [g, modularGroupAction, Subgroup.coe_inv, inv_inv, MonoidHom.coe_mk,
      OneHom.coe_mk] using law g
  rw [map_pow, hv, mul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, uniform, map_one, Units.val_one, one_mul]

/-- Even analytic orders pass to the lower tower factor across the square decomposition
even when the original twisted function has odd order on the coarse curve. -/
theorem lower_eigen_even_orders {r N : ℕ} (rp : 0 < r) (np : 0 < N) (odd : Odd N)
    (f : Functions N) (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    {v k : tower} (nv : v ≠ 0) (nk : k ≠ 0)
    (fac : fieldEmbedding N f.toMul.val * (twistGenerator np odd c w).value = towerMultiply rp v * k^2) :
    ∀ z : ℍ, (2 : ℤ) ∣ -log (towerValuation z v) := by
  let a := fieldEmbedding N f.toMul.val * (twistGenerator np odd c w).value
  have d : towerDivide rp a = v * (towerDivide rp k)^2 := by
    rw [show a = fieldEmbedding N f.toMul.val * (twistGenerator np odd c w).value from rfl,
      fac, map_mul, towerDivide_multiply, map_pow]
  intro z
  have ev : (2 : ℤ) ∣ -log (towerValuation (dividePoint rp z) a) := by
    simpa only [a, map_mul, twistGenerator_valuation, mul_one, Nat.cast_ofNat] using inside (dividePoint rp z)
  have nk' := (map_ne_zero (towerDivide rp)).mpr nk
  rw [← towerValuation_divide rp, d, map_mul, map_pow,
    log_mul ((map_ne_zero _).mpr nv) (pow_ne_zero _ ((map_ne_zero _).mpr nk')),
    log_pow, nsmul_eq_mul] at ev
  obtain ⟨l, hl⟩ := ev
  rw [Nat.cast_ofNat] at hl
  exact ⟨l + log (towerValuation z (towerDivide rp k)), by linarith only [hl]⟩

end OggCES.J0.DyadicCohomology

