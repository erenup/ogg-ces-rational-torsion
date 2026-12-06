import OggCES.GammaOneYangTransformation

/-! # The order at infinity of a product in Yang's lattice -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J1 UpperHalfPlane Function

/-- The numerator of the exponent (N B(g/N)/2), with denominator (12N). -/
def bernoulliNumerator (N g : ℕ) : ℤ := 6*(g:ℤ)^2-6*(g:ℤ)*N+(N:ℤ)^2

/-- The order in the width-one parameter at infinity for exponents in Yang's lattice. -/
def infinityOrder (N : ℕ) (m : ℕ → ℤ) : ℤ :=
  (∑ g ∈ indices N, bernoulliNumerator N g * m g) / (12*(N:ℤ))

/-- Both congruences in Yang's lattice are used before taking the quotient by (12N). -/
theorem numerator_sum_eq_order {N : ℕ} (odd : Odd N) (m : ℕ → ℤ) (lattice : YangLattice N m) :
    ∑ g ∈ indices N, bernoulliNumerator N g*m g = 12*(N:ℤ)*infinityOrder N m := by
  have translation := phase_index_divisible odd m lattice (a:=1) (b:=1) (c:=0) (d:=1) (A:=0)
    (by ring) (by decide)
  simp only [one_mul,zero_sub,mul_neg_one,← sub_eq_add_neg,neg_mul] at translation
  obtain ⟨k,hk⟩ := translation
  obtain ⟨t,ht⟩ := lattice.1
  have divides : 12*(N:ℤ) ∣ ∑ g ∈ indices N, bernoulliNumerator N g * m g := by
    refine ⟨k+(N:ℤ)*t,?_⟩
    calc
      _ = 6*(∑ g ∈ indices N, ((g:ℤ)^2+(-(N:ℤ))*g)*m g) + (N:ℤ)^2*total N m := by
        simp only [total,moment,one_mul,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro g _
        unfold bernoulliNumerator
        ring
      _ = _ := by rw [show (∑ g ∈ indices N, ((g:ℤ)^2+(-(N:ℤ))*g)*m g) = 2*(N:ℤ)*k by
                        simpa only [neg_mul,← sub_eq_add_neg] using hk,ht]; ring
  exact (Int.mul_ediv_cancel' divides).symm

/-- The exponential leading factor of the single function E_g. -/
def leadingTerm (N g : ℕ) (z : ℍ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I*(bernoulliNumerator N g:ℂ)*(z:ℂ)/(12*(N:ℂ)))

/-- The fractional powers of q in the individual factors combine into an integer power. -/
theorem prod_leadingTerm {N : ℕ} (odd : Odd N) (m : ℕ → ℤ) (lattice : YangLattice N m) (z : ℍ) :
    (∏ g ∈ indices N, (leadingTerm N g z)^(m g)) =
      (Periodic.qParam 1 (z:ℂ))^(infinityOrder N m) := by
  have hn : N ≠ 0 := fun e ↦ by simp [e] at odd
  have nz : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let c : ℂ := 2*Real.pi*Complex.I*(z:ℂ)/(12*(N:ℂ))
  have single (g : ℕ) : (leadingTerm N g z)^(m g) =
      Complex.exp (c*((bernoulliNumerator N g*m g:ℤ):ℂ)) := by
    rw [leadingTerm,← Complex.exp_int_mul,Int.cast_mul]
    congr 1
    dsimp [c]
    ring
  simp_rw [single]
  rw [← Complex.exp_sum,← Finset.mul_sum,← Int.cast_sum,numerator_sum_eq_order odd m lattice,
    Periodic.qParam,← Complex.exp_int_mul]
  congr 1
  dsimp [c]
  push_cast
  field_simp

end OggCES.J1.Yang
