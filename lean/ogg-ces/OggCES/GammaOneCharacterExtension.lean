import OggCES.GammaOneDilationQuotient
import OggCES.DyadicCongruenceProjection

/-! # Extending prime-to-p congruence characters from Γ₁ subgroups -/

noncomputable section
namespace OggCES.J1.Dilation

open CongruenceSubgroup OggCES.J0 CongruenceFourier CubicDescent CubicCharacter DyadicCohomology
open scoped MatrixGroups

private def integralReduction (m : ℕ) : SL(2,ℤ) →* (reduceOn 1 m).range :=
  (reduceOn 1 m).rangeRestrict.comp ((MonoidHom.id SL(2,ℤ)).codRestrict (Gamma0 1)
    (fun _ ↦ Gamma0_mem.mpr (Subsingleton.elim _ _)))

/-- Modulo any modulus prime to p, a subgroup containing Γ(pᵏ) has the
same reduction image as the full integral modular group. -/
theorem away_reduction_surjective {p k m : ℕ} [Fact p.Prime] (hk : 0 < k)
    (cop : p.Coprime m) {H : Subgroup SL(2,ℤ)} (inc : Gamma (p^k) ≤ H) :
    Function.Surjective ((integralReduction m).comp H.subtype) := by
  intro b
  obtain ⟨g,eqn⟩ := pairReduction_surjective hk (one_dvd m) cop (1,b)
  have near : g.val ∈ Gamma (p^k) := Gamma_mem'.mpr (congrArg Prod.fst eqn)
  exact ⟨⟨g.val,inc near⟩,congrArg Prod.snd eqn⟩

/-- Every congruence character of exponent n coprime to p extends to an
integral modular-group character of the same exponent if the source contains
a principal p-power level and is unipotent modulo p. -/
theorem extend_congruence_character {p k M n : ℕ} [Fact p.Prime] (hk : 0 < k)
    (div : p ∣ M) (cop : p.Coprime n) {H : Subgroup SL(2,ℤ)}
    (inc : Gamma (p^k) ≤ H) (upper : H ≤ Gamma1 M)
    {A : Type*} [Group A] (χ : H →* A) (tors : ∀ g, χ g ^ n = 1)
    {t : ℕ} (ht : 0 < t) (period : ∀ g : H, g.val ∈ Gamma t → χ g = 1) :
    ∃ ψ : SL(2,ℤ) →* A, (∀ g : H, ψ g.val = χ g) ∧ ∀ g, ψ g ^ n = 1 := by
  let m := ordCompl[p] t
  let e := t.factorization p
  have away : p.Coprime m := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Fact.out ht.ne')
  let ρ := (integralReduction m).comp H.subtype
  have onto : Function.Surjective ρ := away_reduction_surjective hk away inc
  have ker : ρ.ker ≤ χ.ker := by
    intro g mem
    have off : g.val ∈ Gamma m := Gamma_mem'.mpr (congrArg Subtype.val (ρ.mem_ker.mp mem))
    have near := gammaOne_power_principal div (upper g.property) e
    have both := mem_principal_mul (away.pow_left e) near ((Gamma m).pow_mem off (p^e))
    have size : p^e*m = t := Nat.ordProj_mul_ordCompl_eq_self t p
    rw [size] at both
    have zero := period (g^(p^e)) both
    rw [map_pow] at zero
    exact (pow_eq_one_iff_of_coprime (cop.pow_left e)).mp ⟨zero,tors g⟩
  let χ₀ := ρ.liftOfSurjective onto ⟨χ,ker⟩
  have eval (g : H) : χ₀ (ρ g) = χ g := MonoidHom.liftOfRightInverse_comp_apply ..
  refine ⟨χ₀.comp (integralReduction m),eval,fun g ↦ ?_⟩
  obtain ⟨h,eqn⟩ := onto (integralReduction m g)
  change χ₀ (integralReduction m g) ^ n = 1
  rw [← eqn,eval,tors]

/-- The shifted upper group in the prime-power descent satisfies the
hypotheses of the extension theorem for every p≠ℓ. -/
theorem shifted_character_extends {p M n : ℕ} [Fact p.Prime] (div : p ∣ M)
    (cop : p.Coprime n) {k : ℕ} (level : p*M = p^(k+1)) {A : Type*} [Group A]
    (χ : shiftedGammaOne p M →* A) (tors : ∀ g, χ g ^ n = 1)
    {t : ℕ} (ht : 0 < t) (period : ∀ g : shiftedGammaOne p M, g.val ∈ Gamma t → χ g = 1) :
    ∃ ψ : SL(2,ℤ) →* A, (∀ g : shiftedGammaOne p M, ψ g.val = χ g) ∧ ∀ g, ψ g ^ n = 1 := by
  have hp := (Fact.out : p.Prime).pos
  apply extend_congruence_character (Nat.succ_pos k) div cop _ (shifted_le hp) χ tors ht period
  rw [← level]
  exact principal_le_shifted hp

end OggCES.J1.Dilation

