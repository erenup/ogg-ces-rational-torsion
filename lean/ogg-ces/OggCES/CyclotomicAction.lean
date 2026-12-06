import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # The cyclotomic automorphism used in prime descent

This gives the absolute Galois element of Lemma σ₀ on the actual algebraic
closure of ℚ. The reduction of its exponent at ℓ is four even when the
congruence level m has other prime divisors or contains a higher power of ℓ.
-/

section

namespace OggCES.J0

open IsCyclotomicExtension

/-- The same a specifies a finite-level unit, an automorphism on all m-th
roots of unity, and the fourth-power action on every ℓ-th root of unity. -/
theorem exists_cyclotomic_square {m ℓ : ℕ} (hm : 0 < m) (hp : ℓ.Prime)
    (hℓ : 5 ≤ ℓ) (dvd : ℓ ∣ m) :
    ∃ (a : (ZMod m)ˣ) (σ : Gal(AlgebraicClosure ℚ/ℚ)),
      ((ZMod.unitsMap dvd a : (ZMod ℓ)ˣ) : ZMod ℓ) = 2 ∧
      (∀ ζ : AlgebraicClosure ℚ, ζ ^ m = 1 → σ ζ = ζ ^ ((a ^ 2 : (ZMod m)ˣ) : ZMod m).val) ∧
      (∀ ζ : AlgebraicClosure ℚ, ζ ^ ℓ = 1 → σ ζ = ζ ^ 4) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : Fact ℓ.Prime := ⟨hp⟩
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective dvd (Units.mk0 2 htwo)
  have ha2 : ((ZMod.unitsMap dvd a : (ZMod ℓ)ˣ) : ZMod ℓ) = 2 := congrArg Units.val ha
  let : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨AlgebraicClosure.isAlgClosed _, AlgebraicClosure.isAlgebraic _⟩
  let : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal _ _
  let E := CyclotomicField m ℚ
  let _ : NeZero (m : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  let _ : IsCyclotomicExtension {m} ℚ E := CyclotomicField.isCyclotomicExtension m ℚ
  let i : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra E (AlgebraicClosure ℚ) := i.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ E (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ (i.commutes x).symm)
  let χ := (autEquivPow E (Polynomial.cyclotomic.irreducible_rat hm)).symm (a^2)
  let σ := χ.liftNormal (AlgebraicClosure ℚ)
  let j := algebraMap E (AlgebraicClosure ℚ)
  let e := ((a ^ 2 : (ZMod m)ˣ) : ZMod m).val
  have action (ζ : AlgebraicClosure ℚ) (hζ : ζ ^ m = 1) : σ ζ = ζ ^ e := by
    have hr := (zeta_spec m ℚ E).map_of_injective j.injective
    obtain ⟨k, _, rfl⟩ := hr.eq_pow_of_pow_eq_one hζ
    have hz : σ (j (zeta m ℚ E)) = j (zeta m ℚ E) ^ e := by
      change χ.liftNormal _ (algebraMap E _ _) = _
      have hpow : (zeta_spec m ℚ E).autToPow ℚ χ = a ^ 2 :=
        (autEquivPow E (Polynomial.cyclotomic.irreducible_rat hm)).apply_symm_apply _
      have hzeta := (zeta_spec m ℚ E).autToPow_spec ℚ χ
      rw [hpow] at hzeta
      rw [AlgEquiv.liftNormal_commutes, ← hzeta, map_pow]
    rw [map_pow, hz, pow_right_comm]
  refine ⟨a, σ, ha2, action, ?_⟩
  intro ζ hζ
  have hmζ : ζ ^ m = 1 := by obtain ⟨b, hb⟩ := dvd; rw [hb, pow_mul, hζ, one_pow]
  rw [action ζ hmζ]
  apply pow_eq_pow_of_modEq _ hζ
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hval : (e : ZMod ℓ) = (ZMod.castHom dvd (ZMod ℓ)) (((a ^ 2 : (ZMod m)ˣ) : ZMod m)) := by
    rw [← ZMod.natCast_zmod_val (((a ^ 2 : (ZMod m)ˣ) : ZMod m)), map_natCast]
  rw [hval, Units.val_pow_eq_pow_val, map_pow]
  change ((ZMod.unitsMap dvd a : (ZMod ℓ)ˣ) : ZMod ℓ)^2 = (4 : ℕ)
  rw [ha2]
  norm_num

end OggCES.J0
