import OggCES.DyadicModularCharacter
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Complex.Basic

/-! # Dyadic characters of the modular group -/

namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

/-- Evaluate a residue exponent at an element whose fourth power is one. -/
def evaluateFourthRoot {G : Type*} [Monoid G] (t : G) (four : t^4=1) :
    Multiplicative (ZMod 4) →* G where
  toFun u := t^u.toAdd.val
  map_one' := by change t^(0:ZMod 4).val=1; simp
  map_mul' u v := by
    change t^(u.toAdd+v.toAdd).val=t^u.toAdd.val*t^v.toAdd.val
    rw [ZMod.val_add,← pow_eq_pow_mod _ four,pow_add]

private theorem agree_on_modular_generators {G : Type*} [Group G] (f h : SL(2,ℤ) →* G)
    (s : f S=h S) (t : f T=h T) : f=h := by
  apply DFunLike.ext
  intro g
  have mem : g ∈ Subgroup.closure ({S,T} : Set SL(2,ℤ)) :=
    SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top g
  induction mem using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | eqn
    · exact s
    obtain rfl : g=T := eqn
    exact t
  | one => simp
  | mul g h _ _ ih jh => simp only [map_mul,ih,jh]
  | inv g _ ih => simp only [map_inv,ih]

/-- Every homomorphism from SL₂(ℤ) to a commutative group with 2-power
order on T factors through the explicit exponent modulo four. -/
theorem dyadic_character_factors {G : Type*} [CommGroup G] (χ : SL(2,ℤ) →* G)
    {k : ℕ} (kill : (χ T)^(2^k)=1) :
    (χ T)^4=1 ∧ ∀ g, χ g = (χ T)^(quarticExponent g).val := by
  let s := χ S
  let t := χ T
  have s4 : s^4=1 := by
    simpa only [map_pow,map_one] using congrArg χ (by decide : S^4 = (1:SL(2,ℤ)))
  have rel : s^3*t^3 = s^2 := by
    simpa only [map_pow,map_mul,mul_pow] using congrArg χ (by decide : (S*T)^3=S^2)
  have st : s*t^3=1 := by
    apply mul_left_cancel (a:=s^2)
    rw [← mul_assoc,← pow_succ,rel,mul_one]
  have t12 : t^12=1 := by
    have e := congrArg (fun z : G ↦ z^4) st
    simpa only [mul_pow,s4,one_mul,← pow_mul,one_pow] using e
  have low : (t^4)^3=1 := by rwa [← pow_mul]
  have high : (t^4)^(2^k)=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,kill,one_pow]
  have cop : Nat.Coprime 3 (2^k) := (by decide : Nat.Coprime 3 2).pow_right k
  have t4 : t^4=1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one low) (orderOf_dvd_of_pow_eq_one high))
  have same : s=t := calc
    s = (s*t^3)*t := by rw [mul_assoc,← pow_succ,t4,mul_one]
    _ = t := by rw [st,one_mul]
  let c := (evaluateFourthRoot t t4).comp psiTwo
  have hS : c S = t := by change t^(quarticExponent S).val=t; rw [quartic_S]; exact pow_one _
  have hT : c T = t := by change t^(quarticExponent T).val=t; rw [quartic_T]; exact pow_one _
  have eqn := agree_on_modular_generators χ c (same.trans hS.symm) hT.symm
  exact ⟨t4,fun g ↦ DFunLike.congr_fun eqn g⟩

/-- The sign character in a coefficient ring, presented using the quartic exponent. -/
def signCharacter (K : Type*) [CommRing K] : SL(2,ℤ) →* Kˣ :=
  (evaluateFourthRoot (-1:Kˣ) (by norm_num)).comp psiTwo

theorem quartic_even_principal_two {g : SL(2,ℤ)} (hg : g ∈ Gamma 2) : (quarticExponent g).val % 2 = 0 := by
  let r := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have rule : ∀ a b c d : ZMod 4, r a=1 → r b=0 → r c=0 → r d=1 → (quarticFormula a b c d).val % 2=0 := by decide
  obtain ⟨a,b,c,d⟩ := Gamma_mem.mp hg
  exact rule _ _ _ _ (by simpa only [map_intCast] using a) (by simpa only [map_intCast] using b)
    (by simpa only [map_intCast] using c) (by simpa only [map_intCast] using d)

theorem sign_principal_two (K : Type*) [CommRing K] {g : SL(2,ℤ)} (hg : g ∈ Gamma 2) :
    signCharacter K g = 1 := by
  change (-1:Kˣ)^(quarticExponent g).val = 1
  rw [pow_eq_pow_mod _ (by simp : (-1:Kˣ)^2=1),quartic_even_principal_two hg,pow_zero]

/-- The only complex quadratic characters of SL₂(ℤ) are the trivial character and sign. -/
theorem quadratic_character_cases (χ : SL(2,ℤ) →* ℂˣ) (square : ∀ g, (χ g)^2=1) :
    χ=1 ∨ χ=signCharacter ℂ := by
  have cls := (dyadic_character_factors (k:=1) χ (by simpa using square T)).2
  have sq : ((χ T : ℂˣ) : ℂ)^2=1 := congrArg Units.val (square T)
  rcases sq_eq_one_iff.mp sq with one | minus
  · left
    have e : χ T = 1 := Units.ext one
    exact DFunLike.ext _ _ fun g ↦ by rw [cls,e,one_pow]; rfl
  · right
    have e : χ T = -1 := Units.ext minus
    exact DFunLike.ext _ _ fun g ↦ (cls g).trans (by rw [e]; rfl)

end OggCES.J0.DyadicCharacter
