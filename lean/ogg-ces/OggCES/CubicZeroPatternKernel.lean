import OggCES.DeepCubicKernel
import OggCES.CubicEtaModularUnits
import OggCES.OrdinaryTowerRoot
import OggCES.CDTIntegerTheorem

/-! # Zero-pattern applications of the ternary kernel lemmas

Here the orders are taken at the closed points of the affine rational
curve. The congruence tower root is produced by the integer CDT theorem. -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open CongruenceFourier IntegralFourier PadicDisc

private theorem tower_cube_of_pattern {N : ℕ} (pos : 0 < N) (f : jField N) (nf : f.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible pos.ne' f 3)
    (zero : Weierstrass.pattern 3 (Additive.ofMul (fourierUnit 3 f nf)) = 0) :
    ∃ x : tower, x^3 = fieldEmbedding N f :=
  ordinary_tower_root_of_integerCDT CDT.WeakFields.integerCDT pos f nf divisor zero

theorem kernel_away_from_nine_of_pattern {N : ℕ} (pos : 0 < N) (depth : ¬9 ∣ N)
    (f : jField N) (nf : f.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible pos.ne' f 3)
    (zero : Weierstrass.pattern 3 (Additive.ofMul (fourierUnit 3 f nf)) = 0) :
    ∃ (i k : ZMod 3) (c : ℚ) (h : jField N), (¬3 ∣ N → i = 0) ∧ c ≠ 0 ∧ h ≠ 0 ∧
      f = (c : jField N)*etaFactor N pos^i.val*rationalJ N^k.val*h^3 :=
  kernel_away_from_nine pos depth f (fun z ↦ nf (congrArg Subtype.val z))
    (tower_cube_of_pattern pos f nf divisor zero)

theorem kernel_nine_of_pattern {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N)
    (f : jField N) (nf : f.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible pos.ne' f 3)
    (zero : Weierstrass.pattern 3 (Additive.ofMul (fourierUnit 3 f nf)) = 0) :
    ∃ (i k : ZMod 3) (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧
      f = (c : jField N)*rationalEtaCube pos ((by decide : 3 ∣ 9).trans nine)^i.val*
        dilatedEtaCube (cubicDilation_pos N) (cubicDilation_level pos nine)^k.val*h^3 :=
  kernel_nine pos nine f (fun z ↦ nf (congrArg Subtype.val z)) (tower_cube_of_pattern pos f nf divisor zero)

/-- The zero-pattern case of Theorem C(ii) at every level divisible by
nine, with an actual rational modular unit in the kernel of the open divisor. -/
theorem modular_unit_factorization_of_zero_pattern {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N)
    (f : jField N) (nf : f.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible pos.ne' f 3)
    (zero : Weierstrass.pattern 3 (Additive.ofMul (fourierUnit 3 f nf)) = 0) :
    ∃ (c : ℚ) (u : Functions N) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧
      FourierDivisor.openDivisor pos.ne' u = 0 ∧ f = (c : jField N)*u.toMul.val*h^3 := by
  obtain ⟨i,k,c,h,nc,nh,fac⟩ := kernel_nine_of_pattern pos nine f nf divisor zero
  obtain ⟨u,hu,zu⟩ := rationalEtaCube_modular_unit pos ((by decide : 3 ∣ 9).trans nine)
  obtain ⟨v,hv,zv⟩ := dilatedEtaCube_modular_unit pos (cubicDilation_pos N) (cubicDilation_level pos nine)
  refine ⟨c,i.val • u + k.val • v,h,nc,nh,?_,?_⟩
  · rw [map_add,map_nsmul,map_nsmul,zu,zv,nsmul_zero,nsmul_zero,add_zero]
  · change f = (c : jField N)*(u.toMul.val^i.val*v.toMul.val^k.val)*h^3
    rw [hu,hv,← mul_assoc]
    exact fac

end OggCES.J0.CubicCharacter
