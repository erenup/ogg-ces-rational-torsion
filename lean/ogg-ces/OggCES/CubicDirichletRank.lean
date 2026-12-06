import OggCES.CubicKernelBasis
import OggCES.CubicCongruenceElimination
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Cubic Dirichlet characters with no tame cubic component -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CubicCharacter

private theorem cube_exponent_pow (u : MuThree) (n : ℕ) :
    exponent (u^n) = (n : ZMod 3)*exponent u := by
  change (exponentRoot.symm (u^n)).toAdd = _
  rw [map_pow, toAdd_pow, nsmul_eq_mul]
  rfl

private theorem character_power_on_product {A B : Type*} [CommGroup A] [CommGroup B] [IsCyclic A]
    (cop : (Nat.card B).Coprime 3) (χ ψ : A × B →* MuThree) (nontrivial : ψ ≠ 1) :
    ∃ i : ZMod 3, χ = ψ^i.val := by
  obtain ⟨a, gen⟩ := IsCyclic.exists_generator (α:=A)
  have killed (θ : A × B →* MuThree) (b : B) : θ (1,b) = 1 := by
    have eqn : θ (1,b)^(Nat.card B) = 1 := by
      rw [← map_pow, Prod.pow_def, one_pow, pow_card_eq_one']
      exact map_one θ
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_of_pow_eq_one eqn)
      (orderOf_dvd_of_pow_eq_one (muThree_pow _)))
  have determined (θ η : A × B →* MuThree) (at_a : θ (a,1) = η (a,1)) : θ = η := by
    ext ⟨x,b⟩
    obtain ⟨n,rfl⟩ := gen x
    have eqn : (a^n,b) = (a, (1:B))^n*(1,b) := by ext <;> simp
    rw [eqn, map_mul, map_mul, killed, killed, map_zpow, map_zpow, at_a]
  have injective : Function.Injective exponent := Multiplicative.toAdd.injective.comp exponentRoot.symm.injective
  have nz : exponent (ψ (a,1)) ≠ 0 := by
    intro zero
    apply nontrivial (determined ψ 1 (injective ?_))
    simpa [exponent] using zero
  let i := exponent (χ (a,1))/exponent (ψ (a,1))
  refine ⟨i, determined _ _ (injective ?_)⟩
  change exponent (χ (a,1)) = exponent ((ψ (a,1))^i.val)
  rw [cube_exponent_pow, ZMod.natCast_zmod_val, div_mul_cancel₀ _ nz]

/-- If the prime-to-three factor K has totient coprime to three, any nontrivial
cubic character of (ℤ/(3ᵛK))ˣ generates all its cubic characters. -/
theorem cubic_dirichlet_line {v K : ℕ} (kp : 0 < K) (cop : Nat.Coprime 3 K)
    (noTame : K.totient.Coprime 3) (χ ψ : (ZMod (3^v*K))ˣ →* MuThree) (nz : ψ ≠ 1) :
    ∃ i : ZMod 3, χ = ψ^i.val := by
  let _ : NeZero K := ⟨kp.ne'⟩
  let _ := ZMod.isCyclic_units_of_prime_pow 3 (by decide) (by decide) v
  let e := (Units.mapEquiv (ZMod.chineseRemainder (cop.pow_left v)).toMulEquiv).trans MulEquiv.prodUnits
  have bound : (Nat.card (ZMod K)ˣ).Coprime 3 := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have np : ψ.comp e.symm.toMonoidHom ≠ 1 := by
    intro eqn
    apply nz
    apply MonoidHom.ext
    intro z
    exact (congrArg ψ (e.symm_apply_apply z)).symm.trans (DFunLike.congr_fun eqn (e z))
  obtain ⟨i,h⟩ := character_power_on_product bound (χ.comp e.symm.toMonoidHom) _ np
  refine ⟨i, MonoidHom.ext fun z ↦ ?_⟩
  have ev := DFunLike.congr_fun h (e z)
  change χ (e.symm (e z)) = ψ (e.symm (e z))^i.val at ev
  change χ z = ψ z^i.val
  rwa [e.symm_apply_apply] at ev

end OggCES.J0.CubicDescent

