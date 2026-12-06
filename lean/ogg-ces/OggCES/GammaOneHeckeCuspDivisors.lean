import OggCES.GammaOneHeckeRationalCusps
import OggCES.GammaOneHeckeEffectivity

/-! # The good Hecke operator on the diamond orbit of the rational cusp -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodHecke

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N

private theorem theta_on_translate (good : r.Coprime N) (D : Divisor C E) :
    let a := Diamond.pointAction N (ZMod.unitOfCoprime r good)
    theta good (a • D) = onGeometricDivisors N r D - a • D - r • D := by
  dsimp only
  rw [theta_apply,inv_smul_smul]

/-- On the geometric point at infinity, the actual correspondence has r copies of infinity
and one copy of its diamond translate, counted with their multiplicities even when they coincide. -/
theorem hecke_infinity_single (good : r.Coprime N) :
    let v := infinityPlace N
    let a := Diamond.pointAction N (ZMod.unitOfCoprime r good)
    onGeometricDivisors N r (Finsupp.single v 1) = Finsupp.single (a • v) 1 + r • Finsupp.single v 1 := by
  classical
  let v := infinityPlace N
  let d := ZMod.unitOfCoprime r good
  let a := Diamond.pointAction N d
  let B : Divisor C E := Finsupp.single v 1
  let T := onGeometricDivisors N r
  let V := T B - (a • B + r • B)
  have loc (w : GeometricPlace N) (hw : theta good (a • B) w = 0) : V w = 0 := by
    rw [theta_on_translate,Finsupp.sub_apply,Finsupp.sub_apply] at hw
    change (T B - (a • B + r • B)) w = 0
    rw [Finsupp.sub_apply,Finsupp.add_apply]
    change T B w - (a • B) w - (r • B) w = 0 at hw
    omega
  have eff (w : GeometricPlace N) : 0 ≤ V w := by
    by_cases h₀ : w = v
    · subst w
      exact (loc _ (theta_apply_infinity good (a • B))).ge
    by_cases h₁ : w = a • v
    · subst w
      exact (loc _ (theta_apply_diamond_infinity good d (a • B))).ge
    have bw : B w = 0 := Finsupp.single_eq_of_ne h₀
    have aw : (a • B) w = 0 := by
      change (a • (Finsupp.single v 1 : Divisor C E)) w = 0
      rw [SemilinearAut.smul_single,Finsupp.single_eq_of_ne h₁]
    change 0 ≤ (T B - (a • B + r • B)) w
    rw [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,aw,bw,nsmul_zero,zero_add,sub_zero]
    apply onGeometricDivisors_nonneg
    intro u
    by_cases hu : u=v
    · subst u
      change 0 ≤ (Finsupp.single v (1:ℤ)) v
      rw [Finsupp.single_eq_same]
      exact zero_le_one
    · exact (Finsupp.single_eq_of_ne (b := (1:ℤ)) hu).ge
  have deg : Divisor.degree V = 0 := by
    change Divisor.degree (onGeometricDivisors N r B - (a • B + r • B)) = 0
    rw [map_sub,map_add,map_nsmul,degree_onGeometricDivisors good,SemilinearAut.degree_smul,nsmul_eq_mul]
    push_cast
    ring
  have eqn : T B = a • B + r • B := sub_eq_zero.mp (geometric_effective_degree_zero V eff deg)
  exact eqn.trans (congrArg (· + r • B) (SemilinearAut.smul_single a v 1))

/-- The Θ operator annihilates the point divisor at infinity. -/
theorem theta_infinity_single (good : r.Coprime N) : theta good (Finsupp.single (infinityPlace N) 1) = 0 := by
  let d := ZMod.unitOfCoprime r good
  let a := Diamond.pointAction N d
  let B : Divisor C E := Finsupp.single (infinityPlace N) 1
  have hb : onGeometricDivisors N r B = a • B + r • B :=
    (hecke_infinity_single good).trans (congrArg (· + r • B) (SemilinearAut.smul_single a (infinityPlace N) 1).symm)
  have z : a • theta good B = 0 := by
    rw [← theta_diamond good d,theta_on_translate,hb]
    abel
  calc
    _ = a⁻¹ • (a • theta good B) := (inv_smul_smul _ _).symm
    _ = 0 := by rw [z,smul_zero]

/-- Each point divisor in the rational diamond orbit is annihilated, with arbitrary integer coefficient. -/
theorem theta_diamond_infinity_single (good : r.Coprime N) (d : (ZMod N)ˣ) (k : ℤ) :
    theta good (Finsupp.single (Diamond.pointAction N d • infinityPlace N) k) = 0 := by
  let a := Diamond.pointAction N d
  let v := infinityPlace N
  have h : (Finsupp.single (a • v) k : Divisor C E) = k • (a • Finsupp.single v 1) := by
    rw [SemilinearAut.smul_single,Finsupp.smul_single,show k • (1:ℤ) = k by simp]
  change theta good (Finsupp.single (a • v) k) = 0
  rw [h,map_zsmul,theta_diamond good d,theta_infinity_single,smul_zero,zsmul_zero]

/-- Lemma hecke1(b) on all divisors supported on the diamond orbit of infinity, in every positive level. -/
theorem theta_zero_of_diamond_infinity_support (good : r.Coprime N) (D : Divisor C E)
    (support : ∀ w ∈ D.support, ∃ d : (ZMod N)ˣ, w = Diamond.pointAction N d • infinityPlace N) :
    theta good D = 0 := by
  classical
  calc
    theta good D = theta good (∑ w ∈ D.support, Finsupp.single w (D w)) :=
      congrArg (theta good) (Finsupp.sum_single D).symm
    _ = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro w hw
      obtain ⟨d,e⟩ := support w hw
      rw [e,theta_diamond_infinity_single]

end OggCES.J1.HeckeRelation

