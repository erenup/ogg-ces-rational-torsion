import OggCES.GammaOneInvariantCharacter
import OggCES.ReciprocityCentralRigidity
import OggCES.DyadicCharacterUniversality
import OggCES.ModularCubicCharacter
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Values of invariant principal-level characters (Lemma invchar(d)) -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open CongruenceSubgroup ModularGroup OggCES.J0.CongruenceFourier
open OggCES.J0.DyadicCharacter OggCES.J0.CubicCharacter
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

/-- Conjugation invariance for a character on Γ(p). -/
def Invariant {A : Type*} [Group A] (χ : Gamma p →* A) : Prop :=
  ∀ (d : SL(2,ℤ)) (k : Gamma p), χ ⟨d*k.val*d⁻¹,(Gamma_normal p).conj_mem _ k.property d⟩ = χ k

private theorem translation_twelve {A : Type*} [CommGroup A] (φ : SL(2,ℤ) →* A) : (φ T)^12 = 1 := by
  have st := congrArg φ (by decide : (S*T)^3=S^2)
  rw [map_pow,map_pow,map_mul,mul_pow] at st
  have h : φ S*(φ T)^3=1 := by
    apply mul_left_cancel (a:=(φ S)^2)
    rw [← mul_assoc,← pow_succ,st,mul_one]
  have s4 : (φ S)^4=1 := by simpa only [map_pow,map_one] using congrArg φ (by decide : S^4=(1:SL(2,ℤ)))
  have e := congrArg (fun z : A ↦ z^4) h
  change (φ S*(φ T)^3)^4 = 1^4 at e
  simpa only [mul_pow,s4,one_mul,← pow_mul,one_pow] using e

private theorem extend_roots {n : ℕ} (large : 5 ≤ p) (χ : Gamma p →* rootsOfUnity n ℂ)
    (inv : Invariant χ) : ∃ φ : SL(2,ℤ) →* ℂˣ, (∀ k : Gamma p, φ k.val = (χ k).val) ∧
      ∀ d, (φ d)^n=1 := by
  obtain ⟨ψ,onKer⟩ := extend_invariant_character large χ inv
  exact ⟨(rootsOfUnity n ℂ).subtype.comp ψ,fun k ↦ congrArg Subtype.val (onKer k),
    fun d ↦ (mem_rootsOfUnity n _).mp (ψ d).property⟩

/-- The image of an invariant character on Γ(p) has exponent dividing 12. -/
theorem invariant_pow_twelve {A : Type*} [CommGroup A] (large : 5 ≤ p)
    (χ : Gamma p →* A) (inv : Invariant χ) (k : Gamma p) : (χ k)^12=1 := by
  obtain ⟨φ,onKer⟩ := extend_invariant_character large χ inv
  rw [← onKer]
  exact modular_hom_trivial_of_translation (φ^12) (translation_twelve φ) k.val

/-- All invariant ℓ-power characters of Γ(p) are trivial for ℓ≥5. -/
theorem invariant_large_prime_trivial {ℓ : ℕ} (large : 5 ≤ p) (prime : ℓ.Prime) (big : 5 ≤ ℓ)
    {a : ℕ} {A : Type*} [CommGroup A] (χ : Gamma p →* A) (inv : Invariant χ)
    (order : ∀ k, (χ k)^(ℓ^a) = 1) : χ=1 := by
  have cop : ℓ.Coprime 12 := by
    have h2 := (Nat.coprime_primes prime Nat.prime_two).mpr (by omega)
    have h3 := (Nat.coprime_primes prime Nat.prime_three).mpr (by omega)
    exact (h2.mul_right h2).mul_right h3
  exact DFunLike.ext _ _ (fun k ↦ (pow_eq_one_iff_of_coprime (cop.pow_left a)).mp
    ⟨order k,invariant_pow_twelve large χ inv k⟩)

/-- An invariant quadratic character is trivial or the restriction of sign. -/
theorem invariant_quadratic (large : 5 ≤ p) (χ : Gamma p →* rootsOfUnity 2 ℂ) (inv : Invariant χ) :
    (∀ k, (χ k).val = 1) ∨ (∀ k, (χ k).val = signCharacter ℂ k.val) := by
  obtain ⟨φ,onKer,order⟩ := extend_roots large χ inv
  rcases quadratic_character_cases φ order with e | e
  · exact Or.inl (fun k ↦ (onKer k).symm.trans (DFunLike.congr_fun e k.val))
  · exact Or.inr (fun k ↦ (onKer k).symm.trans (DFunLike.congr_fun e k.val))

/-- At all dyadic exponents, the invariant character is a power of the
quartic character, normalized by any chosen primitive fourth root. -/
theorem invariant_dyadic {a : ℕ} (large : 5 ≤ p) (χ : Gamma p →* rootsOfUnity (2^a) ℂ)
    (inv : Invariant χ) (ζ : ℂˣ) (root : IsPrimitiveRoot ζ 4) :
    ∃ i < 4, ∀ k, (χ k).val = (ζ^(quarticExponent k.val).val)^i := by
  obtain ⟨φ,onKer,order⟩ := extend_roots large χ inv
  obtain ⟨four,hval⟩ := dyadic_character_factors φ (order T)
  obtain ⟨i,hi,pow⟩ := root.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity _ _).mpr four)
  refine ⟨i,hi,fun k ↦ ?_⟩
  rw [← onKer,hval,← pow,← pow_mul,← pow_mul,Nat.mul_comm]

private def evaluateCube {A : Type*} [CommGroup A] (t : A) (ht : t^3=1) : Exponents →* A where
  toFun u := t^u.toAdd.val
  map_one' := by change t^(0:ZMod 3).val=1; simp
  map_mul' u v := by
    change t^(u.toAdd+v.toAdd).val=t^u.toAdd.val*t^v.toAdd.val
    rw [ZMod.val_add,← pow_eq_pow_mod _ ht,pow_add]

/-- At all ternary exponents, the invariant character is a power of the
modulo-three character normalized at T. In particular this treats both
μ₃ and μ₉. -/
theorem invariant_ternary {a : ℕ} (large : 5 ≤ p) (χ : Gamma p →* rootsOfUnity (3^a) ℂ)
    (inv : Invariant χ) (ζ : ℂˣ) (root : IsPrimitiveRoot ζ 3) :
    ∃ i < 3, ∀ k, (χ k).val = (ζ^(modularCharacter k.val).toAdd.val)^i := by
  obtain ⟨φ,onKer,order⟩ := extend_roots large χ inv
  have low : ((φ T)^3)^4=1 := by rw [← pow_mul]; exact translation_twelve φ
  have high : ((φ T)^3)^(3^a)=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,order,one_pow]
  have cube : (φ T)^3=1 := (pow_eq_one_iff_of_coprime ((by decide : Nat.Coprime 4 3).pow_right a)).mp ⟨low,high⟩
  let ψ := (evaluateCube (φ T) cube).comp modularCharacter
  have same : φ=ψ := modular_actions_eq_of_central_error ψ φ (by
    change φ T = (φ T)^(modularCharacter T).toAdd.val
    rw [modularCharacter_T]; exact (pow_one _).symm) (fun _ _ ↦ Commute.all ..)
  obtain ⟨i,hi,pow⟩ := root.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity _ _).mpr cube)
  refine ⟨i,hi,fun k ↦ ?_⟩
  calc
    _ = ψ k.val := (onKer k).symm.trans (DFunLike.congr_fun same k.val)
    _ = _ := by
      change (φ T)^(modularCharacter k.val).toAdd.val = _
      rw [← pow,← pow_mul,← pow_mul,Nat.mul_comm]

end OggCES.J1.PrincipalCharacter

