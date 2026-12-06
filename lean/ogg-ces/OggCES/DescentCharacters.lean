/-
SPDX-License-Identifier: Apache-2.0
-/
import OggCES.GammaZeroDescent
import Mathlib.Data.ZMod.Units

/-! # Character restriction in prime descent

A character of Γ₀(M) of exponent ℓ ≥ 5 that vanishes on Γ₀(M) ∩ Γ⁰(r)
is trivial. The assertion applies in particular to characters of congruence
quotients pulled back along their defining surjections.
-/

section

namespace OggCES.J0

open Matrix CongruenceSubgroup
open scoped MatrixGroups

private def translation (M : ℕ) : Gamma0 M :=
  ⟨ModularGroup.T, by rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]⟩

private theorem chi_eq_one_of_translation {M r : ℕ} (hr : r.Prime)
    {B : Type*} [CommGroup B] (χ : Gamma0 M →* B)
    (hH : ∀ g : Gamma0 M, (g.1 0 1 : ZMod r) = 0 → χ g = 1)
    (hT : χ (translation M) = 1) : χ = 1 := by
  have incl : (Gamma0 M) ≤ χ.ker.map (Gamma0 M).subtype := by
    conv_lhs => rw [← gamma0_generated_by_translation M r hr]
    rw [Subgroup.closure_le]
    rintro g (rfl | hg)
    · exact ⟨translation M, hT, rfl⟩
    · exact ⟨⟨g, hg.1⟩, hH _ hg.2, rfl⟩
  ext g
  obtain ⟨z, hz, he⟩ := incl g.property
  have eqv : z = g := Subtype.ext he
  exact eqv ▸ hz

/-- Lift the diagonal matrix diag(2,1/2) modulo p to Γ₀(M). The lower
left entry of the lift is divisible by both M and p. -/
private theorem diagonal_lift (M p : ℕ) (hM : 0 < M) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ g : Gamma0 M, (g.1 0 0 : ZMod p) = 2 ∧ (g.1 0 1 : ZMod p) = 0 ∧
      (g.1 1 0 : ZMod p) = 0 := by
  let m := p*(p*M)
  let _ : NeZero m := ⟨(Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hM)).ne'⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ m := ⟨_, rfl⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h))
    omega
  obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective hd (Units.mk0 2 htwo)
  let A : ℤ := (a.val.val : ℕ)
  let D : ℤ := (a.inv.val : ℕ)
  have inv : ((A*D - 1 : ℤ) : ZMod m) = 0 := by simp [A, D]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 inv
  have hdet : A*D - (p : ℤ)*(p*M*k) = 1 := by
    simp only [m, Nat.cast_mul] at hk
    linear_combination hk
  let g : SL(2, ℤ) := ⟨!![A,(p : ℤ); (p : ℤ)*M*k,D], by simpa [Matrix.det_fin_two_of] using hdet⟩
  have hg : g ∈ Gamma0 M := by
    apply Gamma0_mem.mpr
    change (((p : ℤ)*M*k : ℤ) : ZMod M) = 0
    simp
  refine ⟨⟨g, hg⟩, ?_, ?_, ?_⟩
  · have h := congrArg Units.val ha
    change ZMod.castHom hd (ZMod p) a.val = 2 at h
    rw [← ZMod.natCast_zmod_val a.val, map_natCast] at h
    change (↑((a.val.val : ℕ) : ℤ) : ZMod p) = 2
    exact_mod_cast h
  · simp [g]
  · simp [g]

/-- Restriction of ℓ-torsion characters to the conjugated higher-level
subgroup is injective against the trivial character. -/
theorem character_trivial_on_descent_subgroup {M r ℓ : ℕ} (hM : 0 < M)
    (hr : r.Prime) (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ)
    {B : Type*} [CommGroup B] (χ : Gamma0 M →* B) (torsion : ∀ g, χ g ^ ℓ = 1)
    (hH : ∀ g : Gamma0 M, (g.1 0 1 : ZMod r) = 0 → χ g = 1) : χ = 1 := by
  let T := translation M
  apply chi_eq_one_of_translation hr χ hH
  by_cases same : r = ℓ
  · subst r
    obtain ⟨t, ha, hb, hc⟩ := diagonal_lift M ℓ hM hℓ h5
    let S := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod ℓ))
    have eqmod : S (t.1 * ModularGroup.T) = S (ModularGroup.T ^ (4:ℤ) * t.1) := by
      have hdet : (t.1 0 0 : ZMod ℓ)*t.1 1 1 - t.1 0 1*t.1 1 0 = 1 := by
        simpa using congrArg (Int.cast (R := ZMod ℓ)) ((Matrix.det_fin_two t.1.val).symm.trans t.1.property)
      rw [ha, hb, zero_mul, sub_zero] at hdet
      ext i j
      change (↑((t.1.val * ModularGroup.T.val) i j) : ZMod ℓ) =
        ↑(((ModularGroup.T ^ (4 : ℤ)).val * t.1.val) i j)
      rw [ModularGroup.coe_T, ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc]
      linear_combination -2*hdet
    have hchar := hH ((t*T) / ((T^(4 : ℤ))*t)) (by
      have e : S ((t.1 * ModularGroup.T) / (ModularGroup.T ^ (4 : ℤ)*t.1)) = 1 := by
        rw [map_div, eqmod, div_self']
      exact congrArg (fun a : SL(2, ZMod ℓ) ↦ a 0 1) e)
    have hpow : χ T = χ T ^ (4 : ℕ) := by
      simpa only [map_div, map_mul, map_zpow, div_eq_one, zpow_natCast,
        mul_comm (χ t), mul_left_inj, zpow_ofNat, map_pow] using hchar
    have h3 : χ T ^ (3 : ℕ) = 1 := by
      apply mul_right_cancel (b := χ T)
      simpa only [← pow_succ, one_mul] using hpow.symm
    exact (pow_eq_one_iff_of_coprime ((Nat.coprime_primes hℓ Nat.prime_three).2 (by omega))).1
      ⟨torsion T, h3⟩
  · have kill := hH (T ^ (r : ℤ)) (by
      change (↑((ModularGroup.T ^ (r : ℤ)).val 0 1) : ZMod r) = 0
      rw [ModularGroup.coe_T_zpow]
      simp)
    exact (pow_eq_one_iff_of_coprime ((Nat.coprime_primes hr hℓ).2 same)).1
      ⟨by simpa using kill, torsion T⟩

end OggCES.J0
