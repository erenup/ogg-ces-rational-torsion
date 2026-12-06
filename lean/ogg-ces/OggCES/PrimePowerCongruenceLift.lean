import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Powers of integral matrices in the principal congruence filtration -/

namespace OggCES.J0.CubicDescent
open Matrix CongruenceSubgroup
open scoped MatrixGroups

private theorem pow_first_order {R : Type*} [Ring R] (x : R) (s n : ℕ) :
    ∃ y : R, (1 + s • x) ^ n = 1 + (n * s) • x + (s * s) • y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y + n • (x * x) + s • (y * x), ?_⟩
    rw [pow_succ, hy]
    simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, add_smul]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
    abel

private theorem mem_principal_iff_entries (g : SL(2, ℤ)) (s : ℕ) :
    g ∈ Gamma s ↔ ∀ i j, (s : ℤ) ∣ g i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  rw [Gamma_mem']
  constructor
  · intro h i j
    have e := congrArg (fun a : SL(2, ZMod s) ↦ a i j) h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, sub_eq_zero]
    fin_cases i <;> fin_cases j <;> simpa using e
  · intro h
    ext i j
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j)
    rw [Int.cast_sub, sub_eq_zero] at e
    fin_cases i <;> fin_cases j <;> simpa using e

private theorem mem_principal_iff_matrix (g : SL(2, ℤ)) (s : ℕ) :
    g ∈ Gamma s ↔ ∃ x : Matrix (Fin 2) (Fin 2) ℤ, g.val = 1 + s • x := by
  rw [mem_principal_iff_entries]
  constructor
  · intro h
    choose x hx using h
    refine ⟨x, ?_⟩
    ext i j
    change g.val i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j + s • x i j
    rw [nsmul_eq_mul]
    exact (sub_eq_iff_eq_add.mp (hx i j)).trans (add_comm _ _)
  · rintro ⟨x, hx⟩ i j
    refine ⟨x i j, ?_⟩
    rw [hx, Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul]
    abel

/-- Raising an element of Γ(s) to the r-th power puts it in Γ(rs) if r divides s. -/
theorem pow_mem_principal_mul {r s : ℕ} (div : r ∣ s) {g : SL(2, ℤ)}
    (mem : g ∈ Gamma s) : g ^ r ∈ Gamma (r * s) := by
  obtain ⟨x, hx⟩ := (mem_principal_iff_matrix g s).mp mem
  obtain ⟨y, hy⟩ := pow_first_order x s r
  obtain ⟨b, hb⟩ := div
  apply (mem_principal_iff_matrix _ _).mpr
  refine ⟨x + b • y, ?_⟩
  change g.val ^ r = _
  rw [hx, hy, smul_add, smul_smul, ← add_assoc]
  rw [show r * s * b = s * s by rw [hb]; ring]

/-- After an r-th power enters Γ(r), its r-power iterates enter every Γ(r^e). -/
theorem pow_mem_principal_pow {r : ℕ} {g : SL(2, ℤ)} (mem : g ^ r ∈ Gamma r)
    (e : ℕ) : g ^ (r ^ e) ∈ Gamma (r ^ e) := by
  induction e with
  | zero => simpa using mem_Gamma_one g
  | succ e ih =>
    cases e with
    | zero => simpa using mem
    | succ e =>
      rw [pow_succ r (e + 1), pow_mul]
      simpa only [Nat.mul_comm] using
        pow_mem_principal_mul (dvd_pow_self r (Nat.succ_ne_zero e)) ih

/-- Chinese remainder for membership in principal congruence subgroups. -/
theorem mem_principal_mul {s n : ℕ} (cop : s.Coprime n) {g : SL(2, ℤ)}
    (hs : g ∈ Gamma s) (hn : g ∈ Gamma n) : g ∈ Gamma (s * n) := by
  rw [mem_principal_iff_entries] at hs hn ⊢
  intro i j
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr cop).mul_dvd (hs i j) (hn i j)

end OggCES.J0.CubicDescent

