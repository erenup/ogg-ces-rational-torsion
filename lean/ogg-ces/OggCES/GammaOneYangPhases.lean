import OggCES.J1Patterns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! # Cancellation of the multipliers in Yang's exponent lattice -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J1

/-- Root of unity used for the integral translations of a Siegel characteristic. -/
def phase (N : ℕ) (a : ℤ) : ℂ := Complex.exp (Real.pi * Complex.I * a / N)

theorem phase_add (N : ℕ) (a b : ℤ) : phase N (a+b) = phase N a * phase N b := by
  unfold phase
  rw [← Complex.exp_add,Int.cast_add]
  congr 1
  ring

theorem phase_mul (N : ℕ) (a k : ℤ) : phase N (a*k) = (phase N a)^k := by
  unfold phase
  rw [← Complex.exp_int_mul,Int.cast_mul]
  congr 1
  ring

theorem phase_of_dvd {N : ℕ} (hn : 0 < N) {a : ℤ} (divides : 2*(N:ℤ) ∣ a) :
    phase N a = 1 := by
  obtain ⟨k,rfl⟩ := divides
  unfold phase
  rw [show (Real.pi:ℂ)*Complex.I*(↑(2*(N:ℤ)*k) : ℂ)/N = (k:ℂ)*(2*Real.pi*Complex.I) by
    push_cast
    field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast hn.ne']]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem prod_phase_zpow {ι : Type*} (N : ℕ) (S : Finset ι) (u m : ι → ℤ) :
    (∏ i ∈ S, (phase N (u i))^(m i)) = phase N (∑ i ∈ S, u i*m i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phase]
  | insert i S hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,phase_add,phase_mul,ih]

private theorem parity_matrix (a b c d A : ZMod 2) (diagonal : a=1+A)
    (det : a*d-b*c=1) : a*b+(A-b) = 0 := by decide +revert

/-- The translation part of the multiplier is trivial on the exponent lattice
at every odd level. The proof uses the determinant-one equation modulo two. -/
theorem phase_index_divisible {N : ℕ} (odd : Odd N) (m : ℕ → ℤ) (lattice : YangLattice N m)
    {a b c d A : ℤ} (diagonal : a=1+(N:ℤ)*A) (det : a*d-b*c=1) :
    2*(N:ℤ) ∣ ∑ g ∈ indices N, (a*b*(g:ℤ)^2+(N:ℤ)*(A-b)*g)*m g := by
  let s₁ := moment N (fun g ↦ (g:ℤ)) m
  obtain ⟨t,ht⟩ := lattice.2
  have nmod : (N : ZMod 2) = 1 := by
    obtain ⟨k,hk⟩ := odd
    rw [hk]
    push_cast
    rw [show (2:ZMod 2) = 0 by decide,zero_mul,zero_add]
  have linear : ((squareMoment N m : ℤ) : ZMod 2) = (s₁ : ZMod 2) := by
    dsimp [s₁,squareMoment,moment]
    push_cast
    apply Finset.sum_congr rfl
    intro g _
    rw [ZMod.pow_card]
  have tmod : (s₁ : ZMod 2) = (t : ZMod 2) := by
    rw [← linear,ht,Int.cast_mul,Int.cast_natCast,nmod,one_mul]
  have diag2 : (a : ZMod 2) = 1+(A : ZMod 2) := by
    rw [diagonal,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_natCast,nmod,one_mul]
  have det2 : (a : ZMod 2)*d-b*c=1 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 2)) det
  have sign := parity_matrix _ _ _ _ _ diag2 det2
  have even : (2:ℤ) ∣ a*b*t+(A-b)*s₁ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [tmod,← add_mul,sign,zero_mul]
  obtain ⟨k,hk⟩ := even
  refine ⟨k,?_⟩
  calc
    _ = a*b*squareMoment N m+(N:ℤ)*(A-b)*s₁ := by
      simp only [squareMoment,s₁,moment,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = (N:ℤ)*(a*b*t+(A-b)*s₁) := by rw [ht]; ring
    _ = _ := by rw [hk]; ring

end OggCES.J1.Yang

