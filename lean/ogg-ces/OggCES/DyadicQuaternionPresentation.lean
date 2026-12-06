import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Lifting the defining relations of a generalized quaternion group -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
variable {G : Type*} [Group G]

/-- Taking powers with the exponent read in ℤ/d when the d-th power is one. -/
def residuePower {d : ℕ} (x : G) (period : x^d=1) : ZMod d →+ Additive G :=
  ZMod.lift d ⟨zmultiplesHom (Additive G) (Additive.ofMul x),by
    change x^(d:ℤ)=1
    simpa only [zpow_natCast] using period⟩

@[simp] theorem residuePower_intCast {d : ℕ} (x : G) (period : x^d=1) (i : ℤ) :
    (residuePower x period (i:ZMod d)).toMul=x^i := by
  unfold residuePower
  rw [ZMod.lift_coe]
  rfl

private def quaternionEval {n : ℕ} (x y : G) (per : x^(2*n)=1) : QuaternionGroup n → G
  | .a i => (residuePower x per i).toMul
  | .xa i => y*(residuePower x per i).toMul

/-- The two standard generators give a homomorphism whenever their
three defining relations hold; the codomain need not be abelian. -/
def quaternionLift {n : ℕ} (x y : G) (per : x^(2*n)=1) (sq : y^2=x^n)
    (rev : x*y=y*x⁻¹) : QuaternionGroup n →* G where
  toFun := quaternionEval x y per
  map_one' := (residuePower x per).map_zero
  map_mul' := by
    let c (i : ZMod (2*n)) := (residuePower x per i).toMul
    have add (i j : ZMod (2*n)) : c (i+j)=c i*c j := (residuePower x per).map_add _ _
    have atN : c (n:ZMod (2*n))=x^n := by
      simpa only [Int.cast_natCast,zpow_natCast] using residuePower_intCast x per (n:ℤ)
    have move (i : ZMod (2*n)) : c i*y=y*c (-i) := by
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective i
      have h : SemiconjBy y x⁻¹ x := rev.symm
      change (residuePower x per _).toMul*y=y*(residuePower x per _).toMul
      rw [← Int.cast_neg,residuePower_intCast,residuePower_intCast,zpow_neg]
      simpa only [inv_zpow] using (h.zpow_right z).eq.symm
    rintro (i|i) (j|j)
    · exact add _ _
    · change y*c (j-i)=c i*(y*c j)
      rw [← mul_assoc,move,mul_assoc,← add]
      congr 2
      abel
    · change y*c (i+j)=y*c i*c j
      rw [add,mul_assoc]
    · change c ((n:ZMod (2*n))+j-i)=(y*c i)*(y*c j)
      calc
        _ = c (n:ZMod (2*n)) * (c (-i)*c j) := by rw [← add,← add]; congr 1; abel
        _ = (y*y) * (c (-i)*c j) := by rw [atN,← sq,pow_two]
        _ = y*((y*c (-i))*c j) := by simp only [mul_assoc]
        _ = _ := by rw [← move]; simp only [mul_assoc]

@[simp] theorem quaternionLift_a_int {n : ℕ} (x y : G) (per : x^(2*n)=1)
    (sq : y^2=x^n) (rev : x*y=y*x⁻¹) (i : ℤ) :
    quaternionLift x y per sq rev (.a i)=x^i := residuePower_intCast x per i

@[simp] theorem quaternionLift_xa_int {n : ℕ} (x y : G) (per : x^(2*n)=1)
    (sq : y^2=x^n) (rev : x*y=y*x⁻¹) (i : ℤ) :
    quaternionLift x y per sq rev (.xa i)=y*x^i := congrArg (y*·) (residuePower_intCast x per i)

theorem quaternionHom_ext {n : ℕ} [NeZero (2*n)] {f g : QuaternionGroup n →* G}
    (x : f (.a 1)=g (.a 1)) (y : f (.xa 0)=g (.xa 0)) : f=g := by
  have powers (i : ZMod (2*n)) : f (.a i)=g (.a i) := by
    have h := congrArg (fun z ↦ z^i.val) x
    simpa only [← map_pow,QuaternionGroup.a_one_pow,ZMod.natCast_zmod_val] using h
  ext z
  cases z with
  | a i => exact powers i
  | xa i =>
    have h : (QuaternionGroup.xa (0:ZMod (2*n)))*(.a i)=.xa i := by simp
    rw [← h,map_mul,map_mul,y,powers]

end OggCES.J0.DyadicCohomology

