module
public import OggCES.CDTLambdaFixedField

/-! The Hauptmodul for an elliptic curve with a marked point of order two,
in the arithmetic Fourier tower. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CDTLambdaCoordinate
open ModularForm UpperHalfPlane Matrix ModularGroup CongruenceSubgroup CongruenceFourier TraceCongruence
open scoped MatrixGroups

def markedTwoValue : tower := (2-lambdaGenerator.value)^2/(1-lambdaGenerator.value)

private theorem lambda_ne_one_tower : lambdaGenerator.value ≠ 1 := by
  intro e
  have bad : T ∉ Gamma 2 := by rw [Gamma_mem]; decide
  exact bad ((lambda_tower_fixed_iff T).mp (by simp [e]))

theorem lambda_T_tower : modularSlash T lambdaGenerator.value =
    lambdaGenerator.value / (lambdaGenerator.value-1) := by
  let v : Fin 2 → TowerGenerator := ![lambdaGenerator.slash T,lambdaGenerator]
  let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let P := x*(y-1)-y
  have val (z : ℍ) : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (v k).f z) P = 0 := by
    have h := (div_mul_cancel₀ (lambda z) (sub_ne_zero.mpr (lambda_ne_one z)))
    simp [P,v,x,y,TowerGenerator.slash_f,SL_slash_apply,lambdaGenerator]
    change lambda (T • z)*(lambda z-1)-lambda z = 0
    rw [lambda_T]
    exact sub_eq_zero.mpr h
  have rel := (TowerGenerator.relation_order_iff v P).mpr (fun z ↦ by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact .of_forall fun t ↦ val (ofComplex t))
  apply (eq_div_iff (sub_ne_zero.mpr lambda_ne_one_tower)).mpr
  rw [modularSlash_value]
  simpa [P,v,x,y,sub_eq_zero] using rel

private theorem gamma_zero_two (g : SL(2,ℤ)) :
    g ∈ Gamma0 2 ↔ g ∈ Gamma 2 ∨ g*T⁻¹ ∈ Gamma 2 := by
  let red : SL(2,ℤ) →* SL(2,ZMod 2) := SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
  let m := (red g).val
  have calc2 : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det = 1 → (A 1 0 = 0 ↔ A = 1 ∨ A = !![1,1;0,1]) := by decide
  have facts := calc2 m (red g).property
  rw [Gamma0_mem,Gamma_mem',Gamma_mem']
  change m 1 0 = 0 ↔ red g = 1 ∨ red (g*T⁻¹) = 1
  rw [map_mul,map_inv,mul_inv_eq_one]
  have rv : (red T).val = !![1,1;0,1] := by decide
  apply facts.trans
  apply or_congr
  · exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  · rw [← rv]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

private theorem fibers {F : Type*} [Field F] (x y : F) (nx : x ≠ 1) (ny : y ≠ 1) :
    (2-y)^2/(1-y) = (2-x)^2/(1-x) ↔ y=x ∨ y=x/(x-1) := by
  rw [div_eq_div_iff (sub_ne_zero.mpr ny.symm) (sub_ne_zero.mpr nx.symm),eq_div_iff (sub_ne_zero.mpr nx)]
  rw [← sub_eq_zero (a:=y) (b:=x),← sub_eq_zero (a:=y*(x-1)) (b:=x),← mul_eq_zero]
  constructor <;> intro h <;> linear_combination -h

theorem markedTwo_tower_fixed_iff (g : SL(2,ℤ)) :
    modularSlash g markedTwoValue = markedTwoValue ↔ g ∈ Gamma0 2 := by
  let x := lambdaGenerator.value
  have n : modularSlash g x ≠ 1 := fun h ↦ lambda_ne_one_tower ((modularSlash g).injective (h.trans (map_one _).symm))
  simp only [markedTwoValue,map_div₀,map_pow,map_sub,map_ofNat,map_one]
  rw [fibers _ _ lambda_ne_one_tower n,← lambda_T_tower,lambda_tower_fixed_iff,gamma_zero_two]
  apply or_congr_right
  rw [← lambda_tower_fixed_iff (g*T⁻¹),modularSlash_mul]
  constructor
  · intro h
    change modularSlash T⁻¹ (modularSlash g x) = x
    rw [h,← modularSlash_mul,mul_inv_cancel,modularSlash_one]
  · intro h
    apply (modularSlash T⁻¹).injective
    rw [← modularSlash_mul T T⁻¹,mul_inv_cancel,modularSlash_one]
    exact h

theorem gamma_zero_two_fixed_field :
    slashFixed (Gamma0 2) =
      Subfield.closure ((slashFixed ⊤ : Set tower) ∪ {markedTwoValue}) := by
  have stab : FiniteOrbit.stabilizer modularGroupAction markedTwoValue = Gamma0 2 := by
    ext g
    change modularSlash g⁻¹ markedTwoValue = _ ↔ _
    rw [markedTwo_tower_fixed_iff,Subgroup.inv_mem_iff]
  simpa only [stab,finiteOrbit_fixed_eq] using
    FiniteOrbit.fixed_stabilizer modularGroupAction markedTwoValue (modularGroupAction_finite_orbit markedTwoValue)

end OggCES.J0.CDTLambdaCoordinate
