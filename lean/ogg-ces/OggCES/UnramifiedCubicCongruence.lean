import OggCES.CubicCongruenceElimination

/-! # Cubic characters at levels prime to three

The reduction of Γ₀(N) modulo 3 has the full modular image. An
anti-invariant cubic congruence character kills the principal kernel
there, so the character of the j-root suffices. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

private abbrev redThree : SL(2, ℤ) →* SL(2,ZMod 3) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod 3))

private theorem lift_S {N : ℕ} (cop : ¬3 ∣ N) :
    ∃ h : Gamma0 N, reduceOn N 3 h = redThree S := by
  have nz : (N : ZMod 3) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using cop
  have sq : (N:ZMod 3)*(N:ZMod 3)=1 := (by decide : ∀ a : ZMod 3, a ≠ 0 → a*a=1) _ nz
  refine ⟨translation N ^ (-1:ℤ) * lowerUnipotent N (Multiplicative.ofAdd (N:ℤ)) * translation N ^ (-1:ℤ), ?_⟩
  ext i j
  change ((((T^(-1:ℤ)).val * !![1,0;(N:ℤ)*N,1]) * (T^(-1:ℤ)).val) i j : ZMod 3) = (S i j : ZMod 3)
  rw [coe_T_zpow]
  fin_cases i <;> fin_cases j <;>
    simp [S,Matrix.mul_apply,Fin.sum_univ_two,sq]

/-- Every integral modular matrix has a lift of the same reduction
in Γ₀(N) if 3 does not divide N. -/
theorem lift_mod_three {N : ℕ} (cop : ¬3 ∣ N) (g : SL(2,ℤ)) :
    ∃ h : Gamma0 N, reduceOn N 3 h = redThree g := by
  let H := (reduceOn N 3).range.comap redThree
  have all : ⊤ ≤ H := by
    rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro a (rfl | ha)
    · exact lift_S cop
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨translation N,rfl⟩
  exact all (Subgroup.mem_top g)

/-- The prime-to-three level components disappear for the entire
congruence character, including at prime powers dividing N. -/
theorem unramified_principal_three {N m : ℕ} (cop : ¬3 ∣ N) (hm : 0 < m)
    (χ : Gamma0 N →* MuThree) (period : CongruenceAt m χ) (odd : χ.comp (reflectGammaZero N) = χ⁻¹) :
    CongruenceAt 3 χ := by
  intro g hg
  obtain ⟨_, b, c, _⟩ := Gamma_mem.mp hg
  have cN := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property)
  have cn : IsCoprime (3:ℤ) N := Nat.isCoprime_iff_coprime.mpr (Nat.prime_three.coprime_iff_not_dvd.mpr cop)
  exact trivial_of_off_diagonal hm χ period odd g ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp b)
    (cn.mul_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp c) cN)

/-- Restriction of a power of the character of E₄/η⁸ gives every
anti-invariant cubic congruence character at prime-to-three level. -/
theorem unramified_thetaTwo_power {N m : ℕ} (cop : ¬3 ∣ N) (hm : 0 < m)
    (χ : Gamma0 N →* MuThree) (period : CongruenceAt m χ) (odd : χ.comp (reflectGammaZero N) = χ⁻¹) :
    ∃ k : ZMod 3, χ = (thetaTwo.comp (Gamma0 N).subtype)^k.val := by
  have principal := unramified_principal_three cop hm χ period odd
  choose rep spec using (lift_mod_three cop)
  let ψ : SL(2,ℤ) →* MuThree := {
    toFun := fun g ↦ χ (rep g)
    map_one' := by
      rw [principal.eq_of_reduce_eq (show reduceOn N 3 (rep 1) = reduceOn N 3 1 by rw [spec,map_one,map_one]),map_one]
    map_mul' := fun a b ↦ by
      rw [← map_mul]
      apply principal.eq_of_reduce_eq
      rw [spec,map_mul,map_mul,spec,spec] }
  obtain ⟨k, hk, _⟩ := existsUnique_thetaTwo_power ψ
  refine ⟨k, ?_⟩
  ext g : 1
  change χ g = (thetaTwo ^ k.val) g.val
  rw [hk]
  exact principal.eq_of_reduce_eq (spec g.val).symm

end OggCES.J0.CubicCharacter
