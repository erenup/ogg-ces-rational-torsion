import OggCES.CubicMultiplierGenerators
import OggCES.TowerMultiplyCoordinate

/-! # Parabolic values of the actual multipliers and their dilations -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open CongruenceFourier CongruenceSubgroup Matrix ModularGroup
open scoped MatrixGroups

theorem lower_multiple (N t : ℕ) : (lowerGenerator (N*t)).val = ((lowerGenerator N)^t).val := by
  have add : (Multiplicative.ofAdd (1 : ℤ))^t = Multiplicative.ofAdd (t : ℤ) := by
    apply Multiplicative.toAdd.injective
    simp
  unfold lowerGenerator
  rw [← map_pow,add]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

theorem eta_lower_multiple (m : ℕ) : modularSlash (lowerGenerator (3*m)).val etaGenerator.value =
    towerScalar (thetaB (lowerGenerator 3)^m)*etaGenerator.value := by
  rw [lower_multiple,etaGenerator_slash,map_pow]

theorem gamma_lower_multiple (m : ℕ) : modularSlash (lowerGenerator (3*m)).val gammaGenerator.value =
    towerScalar 1*gammaGenerator.value := by
  rw [gammaGenerator_slash,lower_multiple,Subgroup.coe_pow,map_pow,thetaTwo_lower,one_pow]

private theorem dilated_eta_slash {s : ℕ} (pos : 0 < s) (g : SL(2,ℤ)) (h : Gamma0 3)
    (rel : DilationRel s g h.val) :
    modularSlash g (towerMultiply pos etaGenerator.value) =
      towerScalar (thetaB h) * towerMultiply pos etaGenerator.value := by
  rw [towerMultiply_generator]
  apply generator_eigenvalue
  intro z
  rw [TowerGenerator.multiply_function]
  change etaQuotient (dilatePoint s pos (g • z)) = _ * etaQuotient (dilatePoint s pos z)
  rw [CDT.Ihara.dilation_smul pos rel]
  exact etaQuotient_transform h _

theorem dilated_eta_upper {s : ℕ} (pos : 0 < s) :
    modularSlash T (towerMultiply pos etaGenerator.value) =
      towerScalar (thetaB (translation 3)^s) * towerMultiply pos etaGenerator.value := by
  rw [← map_pow]
  apply dilated_eta_slash
  change DilationRel s T (T^s)
  unfold DilationRel
  rw [← zpow_natCast,coe_T_zpow,coe_T]
  simp

theorem dilated_eta_lower {s : ℕ} (pos : 0 < s) (m : ℕ) :
    modularSlash (lowerGenerator (s*(3*m))).val (towerMultiply pos etaGenerator.value) =
      towerScalar (thetaB (lowerGenerator 3)^m) * towerMultiply pos etaGenerator.value := by
  rw [← map_pow]
  apply dilated_eta_slash
  rw [← lower_multiple]
  simp [DilationRel,lowerGenerator,lowerUnipotent]

theorem exponent_injective : Function.Injective exponent :=
  Multiplicative.toAdd.injective.comp exponentRoot.symm.injective

theorem exponent_product (u v : MuThree) : exponent (u*v) = exponent u + exponent v := by
  simp [exponent]

theorem exponent_nat_power (u : MuThree) (t : ℕ) : exponent (u^t) = (t:ZMod 3)*exponent u := by
  simp [exponent,nsmul_eq_mul]

@[simp] theorem exponent_one : exponent 1 = 0 := by simp [exponent]

end OggCES.J0.CubicCharacter
