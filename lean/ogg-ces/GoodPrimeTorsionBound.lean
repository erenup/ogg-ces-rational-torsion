/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalCuspidal
import RationalHeckeAtChar
import Theorems.Thm_ModularCurve_finite_fixedPoints_frobeniusPushforwardModL_comp_self
import Theorems.Thm_ValuationSubring_exists_pow_prime_pow_eq_self_of_isAlgebraic
import Theorems.Thm_ValuationSubring_isAlgClosed_residueField_algebraicClosure_rat
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Torsion

/-!
# Bounding rational primary torsion by a good fibre

For each good prime, reduction embeds every odd-primary subgroup of the rational
modular Jacobian into the same finite group of Frobenius-fixed special-fibre
classes. Its cardinal therefore gives a common finite set of possible odd
torsion primes at each level.
-/

noncomputable section

namespace ModularCurve
namespace Cuspidal

open IsLocalRing

variable (N : ℕ) [NeZero N]

/-- Classes fixed by the arithmetic Frobenius on the special modular Jacobian. -/
def goodFibreFixed (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    AddSubgroup (JZeroC k N) :=
  (frobeniusPushforwardModL k N p - AddMonoidHom.id _).ker

omit [NeZero N] in
private theorem mem_goodFibreFixed_iff {k : Type*} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (z : JZeroC k N) :
    z ∈ goodFibreFixed N k p ↔ frobeniusPushforwardModL k N p z = z :=
  sub_eq_zero

/-- One good prime gives a common finite bound on the cardinalities of all
odd-primary rational torsion subgroups, including at the residue prime itself. -/
theorem primary_card_dvd_goodFibre (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [CharP (ResidueField A) p]
    (σ : Gal(AlgebraicClosure ℚ/ℚ)) (hσ : A.IsFrobeniusAt σ p) :
    Finite (goodFibreFixed N (ResidueField A) p) ∧
      ∀ (ℓ : ℕ), ℓ.Prime → 2 < ℓ →
        Finite (AddCommGroup.primaryComponent (rationalPoints N) ℓ) ∧
        Nat.card (AddCommGroup.primaryComponent (rationalPoints N) ℓ) ∣
          Nat.card (goodFibreFixed N (ResidueField A) p) := by
  let := ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat A
  have hQ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : @Algebra.IsAlgebraic ℤ (AlgebraicClosure ℚ) _ _ (Ring.toIntAlgebra _) := by
    exact (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)
      (C := AlgebraicClosure ℚ)).mpr hQ
  let F := frobeniusPushforwardModL (ResidueField A) N p
  have h₂ := finite_fixedPoints_frobeniusPushforwardModL_comp_self (ResidueField A)
    (fun a => ValuationSubring.exists_pow_prime_pow_eq_self_of_isAlgebraic A p a) N
  have hfin : Finite (goodFibreFixed N (ResidueField A) p) := by
    let := h₂.to_subtype
    let incl (x : goodFibreFixed N (ResidueField A) p) :
        Function.fixedPoints (F ∘ F) :=
      ⟨x.val, by
        have h : F x.val = x.val := (mem_goodFibreFixed_iff N x.val).mp x.property
        change F (F x.val) = x.val
        rw [h, h]⟩
    exact Finite.of_injective incl (fun _ _ h => Subtype.ext (congrArg (fun z : Function.fixedPoints (F ∘ F) => z.val) h))
  refine ⟨hfin, fun ℓ prime odd => ?_⟩
  let P := AddCommGroup.primaryComponent (rationalPoints N) ℓ
  let red := ((reductionModL A N).comp (rationalPoints N).subtype).comp P.subtype
  let spec : P →+ goodFibreFixed N (ResidueField A) p := red.codRestrict _ fun x => by
    apply (mem_goodFibreFixed_iff N _).mpr
    have e := reductionModL_smul_of_isFrobeniusAt N A (reductionInputsModL_of_not_dvd N hpN A hA)
      σ hσ x.val.val
    rw [x.val.property σ] at e
    exact e.symm
  have hinj : Function.Injective spec := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    apply jZero_reduction_injective_primary_fixed N p hpN A hA ℓ prime odd x.val.val y.val.val
    · intro z hz τ
      rcases Set.mem_insert_iff.mp hz with hx | hy
      · exact hx ▸ x.val.property τ
      · exact (Set.mem_singleton_iff.mp hy) ▸ y.val.property τ
    · obtain ⟨a, ha⟩ := x.property
      exact ⟨a, congrArg Subtype.val ha⟩
    · obtain ⟨a, ha⟩ := y.property
      exact ⟨a, congrArg Subtype.val ha⟩
    · exact congrArg Subtype.val e
  exact ⟨Finite.of_injective spec hinj, AddSubgroup.card_dvd_of_injective spec hinj⟩

/-- At each positive level a single positive integer is divisible by the
order of every odd-primary rational torsion subgroup. -/
theorem exists_primary_card_bound :
    ∃ m : ℕ, 0 < m ∧ ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ →
      Finite (AddCommGroup.primaryComponent (rationalPoints N) ℓ) ∧
      Nat.card (AddCommGroup.primaryComponent (rationalPoints N) ℓ) ∣ m := by
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (N + 1)
  let : Fact p.Prime := ⟨prime⟩
  have hpN : ¬ p ∣ N := fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h).not_gt hp
  obtain ⟨A, σ, hA, hσ⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p, prime⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def prime hA
  obtain ⟨fin, bound⟩ := primary_card_dvd_goodFibre N p hpN A hA σ hσ
  exact ⟨_, Nat.card_pos (α := goodFibreFixed N (ResidueField A) p), bound⟩

/-- Theorem A for every level outside a finite set of odd torsion primes
depending on that level. At each such prime all three primary subgroups vanish. -/
theorem three_primary_outside_finite_set :
    ∃ m : ℕ, 0 < m ∧ ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ¬ ℓ ∣ m →
      let J := rationalPoints N
      let P := AddCommGroup.primaryComponent J ℓ
      AddCommGroup.torsion J ⊓ P = ⊥ ∧ geometricClasses N ⊓ P = ⊥ ∧ rationalClasses N ⊓ P = ⊥ := by
  obtain ⟨m, hm, bound⟩ := exists_primary_card_bound N
  refine ⟨m, hm, fun ℓ prime odd outside => ?_⟩
  let P := AddCommGroup.primaryComponent (rationalPoints N) ℓ
  obtain ⟨fin, dvd⟩ := bound ℓ prime odd
  have hP : P = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    let y : P := ⟨x, hx⟩
    obtain ⟨a, ha⟩ := hx
    have ha' : ℓ ^ a • y = 0 := Subtype.ext ha
    have d₁ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha'
    have d₂ := (addOrderOf_dvd_natCard y).trans dvd
    have cop := (prime.coprime_iff_not_dvd.mpr outside).pow_left a
    have d := Nat.dvd_gcd d₁ d₂
    rw [cop.gcd_eq_one] at d
    have hy : y = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp d)
    exact congrArg (fun z : P => z.val) hy
  change AddCommGroup.torsion (rationalPoints N) ⊓ P = ⊥ ∧
    geometricClasses N ⊓ P = ⊥ ∧ rationalClasses N ⊓ P = ⊥
  simp [hP]

#print axioms primary_card_dvd_goodFibre
#print axioms exists_primary_card_bound
#print axioms three_primary_outside_finite_set

end Cuspidal
end ModularCurve
