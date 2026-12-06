import OggCES.DyadicCocycleExtension
import OggCES.DyadicQuaternionPresentation

/-! # Dyadic factor sets on cyclic and generalized quaternion groups -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
namespace FactorSet
variable {G A : Type*} [Group G] [CommGroup A]

theorem primitive_of_cyclic [Finite G] [IsCyclic G] (ω : FactorSet G A)
    (roots : ∀ a : A, ∀ n : ℕ, 0<n → ∃ b, b^n=a) : ∃ t, ω.IsPrimitive t := by
  obtain ⟨x,gen⟩ := IsCyclic.exists_generator (α:=G)
  let n := Nat.card G
  let u : ω.Extension := ⟨x,1⟩
  have pu : (u^n).base=1 := by
    change ω.projection (u^n)=1
    rw [map_pow]
    exact pow_card_eq_one'
  obtain ⟨b,hb⟩ := roots (u^n).coeff⁻¹ n Nat.card_pos
  let X := ω.scalar b*u
  have period : X^n=1 := by
    rw [show X^n=(ω.scalar b)^n*u^n from (ω.scalar_commute b u).mul_pow n,← map_pow,hb,map_inv,
      ω.scalar_of_base_one _ pu,inv_mul_cancel]
  let E := zmodMulEquivOfGenerator gen (show Nat.card G=n from rfl)
  let s := (residuePower X period).toMultiplicativeLeft.comp E.symm.toMonoidHom
  apply Exists.intro _ (ω.primitive_of_splitting s ?_)
  intro g
  obtain ⟨z,rfl⟩ := gen g
  change ω.projection ((residuePower X period (E.symm (x^z)).toAdd).toMul) = _
  rw [show E.symm (x^z)=Multiplicative.ofAdd (z:ZMod n) from zmodMulEquivOfGenerator_symm_apply_zpow gen rfl z]
  change ω.projection ((residuePower X period (z:ZMod n)).toMul)=x^z
  rw [residuePower_intCast,map_zpow]
  change (1*x)^z=x^z
  rw [one_mul]

private theorem corrected_generators (ω : FactorSet G A)
    (root : ∀ c : A, ∃ d, d^2=c) (x y : G) (n : ℕ) (sq : y^2=x^n) (rev : x*y=y*x⁻¹) :
    ∃ X Y : ω.Extension, X.base=x ∧ Y.base=y ∧ X^(2*n)=1 ∧ Y^2=X^n ∧ X*Y=Y*X⁻¹ := by
  let u : ω.Extension := ⟨x,1⟩
  let v : ω.Extension := ⟨y,1⟩
  let z := v⁻¹*u*v*u
  have zb : z.base=1 := by
    change y⁻¹*x*y*x=1
    rw [mul_assoc y⁻¹ x y,rev]
    group
  let c := z.coeff
  have cz : ω.scalar c=z := ω.scalar_of_base_one _ zb
  obtain ⟨s,hs⟩ := root c⁻¹
  let X := ω.scalar s * u
  have bx : X.base=x := one_mul x
  have con : v⁻¹*X*v*X=1 := by
    let t := ω.scalar s
    calc
      _ = t^2*z := by
        change v⁻¹*(t*u)*v*(t*u)=t^2*(v⁻¹*u*v*u)
        rw [← mul_assoc v⁻¹ t,(ω.scalar_commute s v⁻¹).symm.eq]
        have cr := ω.scalar_commute s (u*v)
        change Commute t (u*v) at cr
        calc
          _ = t*(v⁻¹*((u*v)*t)*u) := by dsimp only [t]; group
          _ = _ := by
            rw [← cr.eq]
            rw [← mul_assoc v⁻¹ t,(ω.scalar_commute s v⁻¹).symm.eq]
            dsimp only [t]; rw [pow_two]; group
      _ = 1 := by change (ω.scalar s)^2*z=1; rw [← map_pow,hs,map_inv,cz,inv_mul_cancel]
  have xr : X*v=v*X⁻¹ := by
    calc
      _ = v*(v⁻¹*X*v*X)*X⁻¹ := by group
      _ = _ := by rw [con,mul_one]
  let w := v^2*(X^n)⁻¹
  have wb : w.base=1 := by
    change ω.projection (v^2*(X^n)⁻¹)=1
    simp only [map_mul,map_inv,map_pow]
    change y^2*(X.base^n)⁻¹=1
    rw [bx,sq,mul_inv_cancel]
  obtain ⟨d,hd⟩ := root w.coeff⁻¹
  let Y := ω.scalar d*v
  have by' : Y.base=y := one_mul y
  have Ys : Y^2=X^n := by
    rw [show Y^2=(ω.scalar d)^2*v^2 from (ω.scalar_commute d v).mul_pow 2,← map_pow,hd,map_inv,
      ω.scalar_of_base_one _ wb]
    change (v^2*(X^n)⁻¹)⁻¹*v^2=X^n
    group
  have flip : X*Y=Y*X⁻¹ := by
    change X*(ω.scalar d*v)=(ω.scalar d*v)*X⁻¹
    rw [← mul_assoc,(ω.scalar_commute d X).symm.eq,mul_assoc,xr,mul_assoc]
  have P : X^(2*n)=1 := by
    have s : SemiconjBy Y X⁻¹ X := flip.symm
    have h := (s.pow_right n).eq
    rw [inv_pow,← Ys] at h
    have two : (Y^2)^2=1 := by
      have H := congrArg (fun z ↦ Y⁻¹*z*(Y^2)) h
      group at H ⊢
      exact H.symm
    rwa [mul_comm,pow_mul,← Ys]
  exact ⟨X,Y,bx,by',P,Ys,flip⟩

/-- Every normalized factor set on a finite generalized quaternion group
with square-divisible coefficients is a coboundary. -/
theorem primitive_quaternion {n : ℕ} [NeZero (2*n)] (ω : FactorSet (QuaternionGroup n) A)
    (root : ∀ c : A, ∃ d, d^2=c) : ∃ t, ω.IsPrimitive t := by
  let x : QuaternionGroup n := .a 1
  let y : QuaternionGroup n := .xa 0
  have sq : y^2=x^n := by simp [x,y,pow_two,QuaternionGroup.a_one_pow]
  have rev : x*y=y*x⁻¹ := by change QuaternionGroup.xa (0-1)=QuaternionGroup.xa (0+(-1)); simp
  obtain ⟨X,Y,bx,by',period,Ys,flip⟩ := corrected_generators ω root x y n sq rev
  let f := quaternionLift X Y period Ys flip
  have h : ω.projection.comp f=MonoidHom.id _ := by
    apply quaternionHom_ext
    · have u := quaternionLift_a_int X Y period Ys flip (1:ℤ)
      simp only [Int.cast_one,zpow_one] at u
      exact (congrArg ω.projection u).trans bx
    · have u := quaternionLift_xa_int X Y period Ys flip (0:ℤ)
      simp only [Int.cast_zero,zpow_zero,mul_one] at u
      exact (congrArg ω.projection u).trans by'
  exact ⟨_,ω.primitive_of_splitting f (fun g ↦ DFunLike.congr_fun h g)⟩

end FactorSet
end OggCES.J0.DyadicCohomology

