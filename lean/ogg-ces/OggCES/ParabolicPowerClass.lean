import OggCES.CubicRationalFactors
import OggCES.ParabolicSupportedRoot
import OggCES.CDTIntegerTheorem
import OggCES.Compat.UnitsModPow

/-! # Invariance of a translated root class and prime-to-degree norm descent -/

noncomputable section
namespace OggCES.J0.ParabolicNorm
open CongruenceFourier CubicCharacter IntegralFourier CongruenceSubgroup
open scoped MatrixGroups

@[instance_reducible] private def powerAction (n : ℕ) : MulAction SL(2,ℤ) (Units.ModPow tower n) where
  smul g := Units.ModPow.map (modularGroupAction g).toMonoidHom n
  one_smul c := QuotientGroup.induction_on c fun u ↦ by
    change (↑(Units.map (modularGroupAction 1).toMonoidHom u) : Units.ModPow tower n) = u
    rw [map_one]; rfl
  mul_smul g h c := QuotientGroup.induction_on c fun u ↦ by
    change (↑(Units.map (modularGroupAction (g*h)).toMonoidHom u) : Units.ModPow tower n) =
      ↑(Units.map (modularGroupAction g).toMonoidHom (Units.map (modularGroupAction h).toMonoidHom u))
    rw [map_mul]; rfl

/-- If one parabolic translate has an n-th root ratio, all elements of
the lower congruence subgroup preserve the n-th power class. -/
theorem invariant_class {M r n : ℕ} (hr : r.Prime) (hn : 0 < n) (x : towerˣ)
    (fixed : x.val ∈ slashFixed (descentSubgroup M r))
    (trans : ∃ b : tower, b^n = modularGroupAction ModularGroup.T x.val / x.val) :
    ∀ g ∈ Gamma0 M, (↑(Units.map (modularSlash g).toMonoidHom x) : Units.ModPow tower n) = x := by
  let _ := powerAction n
  have all : Gamma0 M ≤ MulAction.stabilizer SL(2,ℤ) (x : Units.ModPow tower n) := by
    rw [← gamma0_generated_by_translation M r hr,Subgroup.closure_le]
    rintro g (rfl | hg)
    · obtain ⟨b,pow⟩ := trans
      have nz : b ≠ 0 := by
        intro z
        rw [z,zero_pow hn.ne'] at pow
        exact div_ne_zero ((map_ne_zero _).mpr x.ne_zero) x.ne_zero pow.symm
      apply Units.ModPow.mk_eq_mk_iff.mpr
      refine ⟨Units.mk0 b nz,Units.ext ?_⟩
      change modularGroupAction ModularGroup.T x.val = x.val*b^n
      exact (div_eq_iff x.ne_zero).mp pow.symm |>.trans (mul_comm _ _)
    · have eqn : Units.map (modularGroupAction g).toMonoidHom x = x :=
        Units.ext (fixed g⁻¹ ((descentSubgroup M r).inv_mem hg))
      exact congrArg (fun y : towerˣ ↦ (y : Units.ModPow tower n)) eqn
  intro g hg
  have eqn := all ((Gamma0 M).inv_mem hg)
  change (↑(Units.map (modularSlash g⁻¹⁻¹).toMonoidHom x) : Units.ModPow tower n) = x at eqn
  simpa only [inv_inv] using eqn

def dividedUnit {M r : ℕ} (hr : 0 < r) (f : Functions (r*M)) : towerˣ :=
  Units.map ((towerDivide hr).comp (fieldEmbedding (r*M))).toMonoidHom f.toMul

theorem supported_class {M r ℓ : ℕ} [Fact ℓ.Prime] (hm : 0 < M) (hr : r.Prime) (f : Functions (r*M))
    (divisor : LargePrime.Allowed (FourierDivisor.openDivisor (Nat.mul_pos hr.pos hm).ne') ℓ f)
    (support : ∀ m > 0, ¬r ∣ m → PadicDisc.rationalFourierPattern ℓ (r*M) f m = 0) :
    ∀ g ∈ Gamma0 M, (↑(Units.map (modularSlash g).toMonoidHom (dividedUnit hr.pos f)) : Units.ModPow tower ℓ) =
      dividedUnit hr.pos f := by
  have nz : f.toMul.val.val ≠ 0 := fun e ↦ f.toMul.ne_zero (Subtype.ext e)
  obtain ⟨fix,_,trans⟩ := supported_parabolic_data CDT.WeakFields.integerCDT hm hr.pos f.toMul.val nz
    ((FourierDivisor.openDivisor_multiple_iff _ f ℓ).mp divisor) support
  exact invariant_class hr (Fact.out : ℓ.Prime).pos (dividedUnit hr.pos f) fix trans

/-- Bézout recovers a class of exponent n from its d-th power. -/
theorem recover_class {A : Type*} [CommMonoid A] {n d : ℕ} (cop : d.Coprime n) (x : Units.ModPow A n) :
    (x^d)^(d.gcdA n) = x := by
  have e := congrArg (fun a : ℤ ↦ x^a) (Nat.gcd_eq_gcd_ab d n)
  rw [cop.gcd_eq_one,Nat.cast_one,zpow_one,zpow_add,zpow_mul,zpow_natCast,zpow_mul,zpow_natCast,
    Units.ModPow.pow_eq_one,one_zpow,mul_one] at e
  exact e.symm

end OggCES.J0.ParabolicNorm
