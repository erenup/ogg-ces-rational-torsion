import OggCES.GammaOneFiniteFibreWeil
import OggCES.GammaOneRationalPrimaryReduction
import Theorems.Thm_ModularCurve_genusFF_gammaH_residueField_eq_of_not_dvd
import Theorems.Thm_ValuationSubring_exists_pow_prime_pow_eq_self_of_isAlgebraic
import Theorems.Thm_ValuationSubring_isAlgClosed_residueField_algebraicClosure_rat

/-! # A common Weil bound at a good prime for the odd rational torsion of J₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open AlgebraicCurve ModularCurve CongruenceSubgroup IsLocalRing OggCES.J1.Cuspidal
open P2MW.S_ModularCurve_frobeniusQuadratic_tateModule_jOne.ModularCurve.A2JOneFrobQuad

/-- The number of fixed divisor classes on the good fibre bounds the orders of
all odd primary rational torsion groups at once. It also covers the residue
prime itself when it is odd. -/
theorem exists_common_weil_bound (N r : ℕ) [NeZero N] [Fact r.Prime] (good : ¬ r ∣ N) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ (1+Real.sqrt r)^(2*genusFF (AlgebraicClosure ℚ) (x1FunctionFieldBar N)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → Finite (AddCommGroup.primaryComponent (rationalJOne N) ℓ) ∧
        Nat.card (AddCommGroup.primaryComponent (rationalJOne N) ℓ) ∣ b := by
  obtain ⟨A,σ,lies,frob⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨r,Fact.out⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def (Fact.out : r.Prime) lies
  let := ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat A
  have hQ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : @Algebra.IsAlgebraic ℤ (AlgebraicClosure ℚ) _ _ (Ring.toIntAlgebra _) :=
    (IsFractionRing.comap_isAlgebraic_iff (A:=ℤ) (K:=ℚ) (C:=AlgebraicClosure ℚ)).mpr hQ
  obtain ⟨curve,reduction⟩ := D1_gamma1 N A good lies
  let F := qExpFrobeniusPushforwardModL (ResidueField A) (Gamma1 N) r
  let fixed := (F-AddMonoidHom.id _).ker
  have eqn : (fixed : Set _) = Function.fixedPoints (⇑F) := by
    ext z
    change F z-z=0 ↔ F z=z
    exact sub_eq_zero
  have transl : ModularGroup.T ∈ Gamma1 N := by
    rw [← GammaH_bot N]
    exact translation_mem_GammaH N ⊥
  obtain ⟨fin,bound⟩ := fixed_card_le_weil r (ResidueField A)
    (fun a ↦ ValuationSubring.exists_pow_prime_pow_eq_self_of_isAlgebraic A r a) (Gamma1 N) transl
    (qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental (ResidueField A) (Gamma1 N) curve).1
  have : Finite fixed := @Finite.of_injective _ _ fin.to_subtype (Equiv.setCongr eqn) (Equiv.setCongr eqn).injective
  have genus := genusFF_gammaH_residueField_eq_of_not_dvd N ⊥ good A lies
  rw [GammaH_bot] at genus
  rw [genus] at bound
  refine ⟨Nat.card fixed,Nat.card_pos,?_,fun ℓ prime odd ↦ ?_⟩
  · have size : Nat.card fixed = Nat.card (Function.fixedPoints (⇑F)) := Nat.card_congr (Equiv.setCongr eqn)
    rw [size]
    exact bound
  · let P := AddCommGroup.primaryComponent (rationalJOne N) ℓ
    let red := ((reductionQExpModL A (Gamma1 N)).comp (rationalJOne N).subtype).comp P.subtype
    let spec : P →+ fixed := red.codRestrict fixed (fun x ↦ by
      change F (red x)-red x=0
      apply sub_eq_zero.mpr
      have h := D2_gamma1 N A good lies reduction σ frob x.val.val
      rw [x.val.property σ] at h
      exact h.symm)
    have inj : Function.Injective spec := by
      intro x y e
      obtain ⟨a,ha⟩ := x.property
      obtain ⟨b,hb⟩ := y.property
      exact Subtype.ext (rational_primary_reduction_injective good A lies prime odd x.val y.val
        ⟨a,congrArg Subtype.val ha⟩ ⟨b,congrArg Subtype.val hb⟩ (congrArg Subtype.val e))
    exact ⟨Finite.of_injective spec inj,AddSubgroup.card_dvd_of_injective spec inj⟩

/-- A primary subgroup whose order divides an integer coprime to its prime is trivial. -/
theorem primary_eq_bot_of_card_dvd {G : Type*} [AddCommGroup G] {ℓ b : ℕ} (prime : ℓ.Prime)
    (card : Nat.card (AddCommGroup.primaryComponent G ℓ) ∣ b) (away : ¬ ℓ ∣ b) :
    AddCommGroup.primaryComponent G ℓ = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  let P := AddCommGroup.primaryComponent G ℓ
  let y : P := ⟨x,hx⟩
  obtain ⟨n,hn⟩ := hx
  have kill : ℓ^n • y = 0 := Subtype.ext hn
  have cop := (prime.coprime_iff_not_dvd.mpr away).pow_left n
  have one := Nat.eq_one_of_dvd_coprimes cop (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
    ((addOrderOf_dvd_natCard y).trans card)
  exact congrArg (fun z : P ↦ z.val) (AddMonoid.addOrderOf_eq_one_iff.mp one)

end OggCES.J1.GoodReduction

