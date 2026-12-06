import OggCES.GammaOneYangExponentLattice
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

/-! # The two congruences and the integral basis coefficients of the Yang lattice -/

namespace OggCES.J1.Yang

variable {N : ℕ}

/-- The integer cᵢ with cᵢ ≡ 1 mod 12 and cᵢ ≡ i² mod N from Appendix A. -/
def basisCorrection (cop : N.Coprime 12) (i : ℕ) : ℕ :=
  if i=1 then 1 else (Nat.chineseRemainder cop.symm 1 (i^2)).val

theorem basisCorrection_spec (cop : N.Coprime 12) (i : ℕ) :
    basisCorrection cop i ≡ 1 [MOD 12] ∧ basisCorrection cop i ≡ i^2 [MOD N] := by
  by_cases e : i=1
  · subst i
    simp only [basisCorrection,one_pow]
    exact ⟨rfl,rfl⟩
  · simpa only [basisCorrection,if_neg e] using (Nat.chineseRemainder cop.symm 1 (i^2)).property

theorem basisCorrection_lt (cop : N.Coprime 12) (pos : 0 < N) (i : ℕ) : basisCorrection cop i < 12*N := by
  by_cases e : i=1
  · simp only [basisCorrection,if_pos e]
    omega
  · exact (if_neg e : basisCorrection cop i = _).trans_lt (Nat.chineseRemainder_lt_mul cop.symm 1 (i^2) (by decide) pos.ne')

private theorem moment_dvd_sub (d : ℤ) (u v m : ℕ → ℤ) (eqn : ∀ i ∈ indices N, d ∣ u i - v i) :
    d ∣ moment N u m - moment N v m := by
  rw [moment,moment,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (eqn i hi) _

private theorem dvd_iff_of_difference {d x y : ℤ} (h : d ∣ x-y) : d ∣ y ↔ d ∣ x := by
  refine ⟨fun a ↦ ?_,fun a ↦ ?_⟩
  · simpa only [sub_add_cancel] using dvd_add h a
  · simpa only [sub_sub_cancel] using dvd_sub a h

/-- The original pair of congruences is the single congruence on the
CRT-weighted sum modulo 12N. -/
theorem yangLattice_iff_correction (cop : N.Coprime 12) (m : ℕ → ℤ) :
    YangLattice N m ↔ 12*(N:ℤ) ∣ moment N (fun i ↦ (basisCorrection cop i:ℤ)) m := by
  let c (i : ℕ) : ℤ := basisCorrection cop i
  have first : (12:ℤ) ∣ moment N c m - total N m := by
    apply moment_dvd_sub
    intro i _
    exact (Nat.modEq_iff_dvd.mp (basisCorrection_spec cop i).1.symm)
  have second : (N:ℤ) ∣ moment N c m - squareMoment N m := by
    apply moment_dvd_sub
    intro i _
    simpa only [Nat.cast_pow] using (Nat.modEq_iff_dvd.mp (basisCorrection_spec cop i).2.symm)
  change (12 ∣ total N m ∧ (N:ℤ) ∣ squareMoment N m) ↔ 12*(N:ℤ) ∣ moment N c m
  rw [dvd_iff_of_difference first,dvd_iff_of_difference second]
  exact ⟨fun h ↦ cop.symm.isCoprime.mul_dvd h.1 h.2,
    fun h ↦ ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩⟩

/-- The exponent vectors of the integral basis used for the divisor matrix. -/
def appendixRow (cop : N.Coprime 12) (i j : ℕ) : ℤ :=
  if i=1 then (if j=1 then 12*(N:ℤ) else 0)
  else (if j=i then 1 else 0) - (if j=1 then (basisCorrection cop i:ℤ) else 0)

private theorem moment_delta (w : ℕ → ℤ) (v : ℤ) {i : ℕ} (hi : i ∈ indices N) :
    moment N w (fun j ↦ if j=i then v else 0) = w i*v := by
  simp [moment,mul_ite,hi]

theorem correction_moment_row (cop : N.Coprime 12) (one : 1 ∈ indices N) {i : ℕ} (hi : i ∈ indices N) :
    moment N (fun j ↦ (basisCorrection cop j:ℤ)) (appendixRow cop i) = if i=1 then 12*(N:ℤ) else 0 := by
  let w (j : ℕ) : ℤ := basisCorrection cop j
  have w1 : w 1 = 1 := by simp [w,basisCorrection]
  change moment N w (fun j ↦ if i=1 then (if j=1 then 12*(N:ℤ) else 0) else
    (if j=i then 1 else 0) - (if j=1 then (basisCorrection cop i:ℤ) else 0)) = _
  by_cases e : i=1
  · simp only [if_pos e]
    rw [moment_delta w _ one,w1,one_mul]
  · simp only [if_neg e]
    have distrib (u v : ℕ → ℤ) : moment N w (fun j ↦ u j-v j) = moment N w u - moment N w v := by
      simp only [moment,mul_sub,Finset.sum_sub_distrib]
    rw [distrib,moment_delta w _ hi,moment_delta w _ one,w1,one_mul,mul_one,show (basisCorrection cop i:ℤ)=w i from rfl,sub_self]

theorem appendixRow_admissible (cop : N.Coprime 12) (one : 1 ∈ indices N) {i : ℕ} (hi : i ∈ indices N) :
    YangLattice N (appendixRow cop i) := by
  rw [yangLattice_iff_correction cop,correction_moment_row cop one hi]
  split_ifs <;> simp

end OggCES.J1.Yang

