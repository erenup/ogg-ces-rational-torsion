import OggCES.CDTMarkedTwoRational
import OggCES.DyadicJShiftFourier

/-! # The rational level-two square root of j−1728 in the full congruence tower -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CDTLambdaCoordinate CongruenceSubgroup ModularGroup UpperHalfPlane ModularForm
  IntegralFourier CubicCharacter TraceCongruence
open scoped MatrixGroups

/-- The square root in the Legendre coordinate λ, with leading coefficient +1
for λ = 16 q^(1/2) + ⋯. -/
def legendreSquareRoot {K : Type*} [Field K] (x : K) : K :=
  8*(1+x)*(x-2)*(2*x-1)/(x*(1-x))

private theorem square_formula {K : Type*} [Field K] {x : K} (nz : x ≠ 0) (no : x ≠ 1) :
    legendreSquareRoot x ^ 2 = 256*(1-x+x^2)^3/(x^2*(1-x)^2)-1728 := by
  unfold legendreSquareRoot
  field_simp [nz,sub_ne_zero.mpr no.symm]
  ring

private theorem complement_formula {K : Type*} [Field K] (x : K) :
    legendreSquareRoot (1-x) = -legendreSquareRoot x := by
  unfold legendreSquareRoot
  rw [sub_sub_cancel,mul_comm (1-x) x]
  rw [← neg_div]
  congr 1
  ring

private theorem translate_formula {K : Type*} [Field K] {x : K} (nz : x ≠ 0) (no : x ≠ 1) :
    legendreSquareRoot (x/(x-1)) = -legendreSquareRoot x := by
  have diff : 1-x/(x-1) = -1/(x-1) := by field_simp [sub_ne_zero.mpr no]; ring
  unfold legendreSquareRoot
  rw [diff]
  field_simp [nz,sub_ne_zero.mpr no,sub_ne_zero.mpr no.symm]
  ring

private theorem lambda_avoids {x : tower} (fixed : ∀ g : SL(2,ℤ), modularSlash g x = x) :
    lambdaGenerator.value ≠ x := by
  intro eqn
  have bad : T ∉ Gamma 2 := by rw [Gamma_mem]; decide
  exact bad ((lambda_tower_fixed_iff T).mp (eqn.symm ▸ fixed T))

private theorem lambda_S_tower : modularSlash S lambdaGenerator.value = 1-lambdaGenerator.value := by
  let v : Fin 2 → TowerGenerator := ![lambdaGenerator.slash S,lambdaGenerator]
  let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let P := x+y-1
  have val (z : ℍ) : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun k ↦ (v k).f z) P = 0 := by
    simp [P,v,x,y,TowerGenerator.slash_f,SL_slash_apply,lambdaGenerator]
    change lambda (S • z)+lambda z-1=0
    rw [lambda_S]
    ring
  have rel := (TowerGenerator.relation_order_iff v P).mpr (fun z ↦ by
    apply meromorphicOrderAt_eq_top_iff.mpr
    exact .of_forall fun t ↦ val (ofComplex t))
  rw [modularSlash_value]
  have eqn : (lambdaGenerator.slash S).value+lambdaGenerator.value-1=0 := by simpa [P,v,x,y] using rel
  linear_combination eqn

/-- The level-two Fourier function whose square is j−1728. -/
def gammaThreeTower : tower := legendreSquareRoot lambdaGenerator.value

theorem gammaThreeTower_sq (N : ℕ) :
    gammaThreeTower^2 = fieldEmbedding N (jMinus1728 N).toMul.val := by
  change _ = fieldEmbedding N (rationalJ N - 1728)
  rw [map_sub,map_ofNat,embedding_j,jValue_lambda]
  exact square_formula (lambda_avoids (fun _ ↦ map_zero _)) (lambda_avoids (fun _ ↦ map_one _))

theorem gammaThreeTower_T : modularSlash T gammaThreeTower = -gammaThreeTower := by
  unfold gammaThreeTower
  simp only [legendreSquareRoot,map_div₀,map_sub,map_add,map_mul,map_one,map_ofNat,lambda_T_tower]
  exact translate_formula (lambda_avoids (fun _ ↦ map_zero _)) (lambda_avoids (fun _ ↦ map_one _))

theorem gammaThreeTower_S : modularSlash S gammaThreeTower = -gammaThreeTower := by
  unfold gammaThreeTower
  simp only [legendreSquareRoot,map_div₀,map_sub,map_add,map_mul,map_one,map_ofNat,lambda_S_tower]
  exact complement_formula _

theorem gammaThreeTower_principal {g : SL(2,ℤ)} (hg : g ∈ Gamma 2) :
    modularSlash g gammaThreeTower = gammaThreeTower := by
  simp only [gammaThreeTower,legendreSquareRoot,map_div₀,map_sub,map_add,map_mul,map_one,map_ofNat,
    (lambda_tower_fixed_iff g).mpr hg]

theorem gammaThreeTower_rational (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ gammaThreeTower.val = gammaThreeTower.val := by
  change coefficientEquiv σ (8*(1+lambdaGenerator.value.val)*(lambdaGenerator.value.val-2)*
    (2*lambdaGenerator.value.val-1)/(lambdaGenerator.value.val*(1-lambdaGenerator.value.val))) = _
  simp only [map_div₀,map_mul,map_sub,map_add,map_one,map_ofNat,lambda_series_fixed]
  rfl

end OggCES.J0.DyadicCharacter
