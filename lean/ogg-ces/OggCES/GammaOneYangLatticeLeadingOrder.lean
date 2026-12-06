import OggCES.GammaOneYangDiamond

/-! # Recovering the two Yang congruences from an integral leading exponent -/

noncomputable section
namespace OggCES.J1.Yang

open OggCES.J1

/-- At a level coprime to twelve the Bernoulli formula has integral leading
exponent exactly on Yang's lattice. -/
theorem yangLattice_iff_integral_leading {N : ℕ} (odd : Odd N) (cop : N.Coprime 12) (m : ℕ → ℤ) :
    YangLattice N m ↔ 12*(N:ℤ) ∣ ∑ g ∈ indices N, bernoulliNumerator N g * m g := by
  constructor
  · intro h
    exact ⟨infinityOrder N m,numerator_sum_eq_order odd m h⟩
  · rintro ⟨t,ht⟩
    let L := moment N (fun g ↦ (g:ℤ)) m
    have identity : 6*(squareMoment N m-(N:ℤ)*L)+(N:ℤ)^2*total N m = 12*(N:ℤ)*t := by
      rw [← ht]
      simp only [L,squareMoment,total,moment,mul_sub,Finset.mul_sum,one_mul,
        ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      unfold bernoulliNumerator
      ring
    have par : (2:ℤ) ∣ squareMoment N m-(N:ℤ)*L := by
      change (2:ℤ) ∣ (∑ g ∈ indices N, (g:ℤ)^2*m g)-(N:ℤ)*∑ g ∈ indices N, (g:ℤ)*m g
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro g _
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      obtain ⟨b,hb⟩ := odd
      have n1 : (N : ZMod 2) = 1 := by
        rw [hb]
        push_cast
        rw [show (2 : ZMod 2) = 0 by decide,zero_mul,zero_add]
      push_cast
      rw [n1,one_mul,ZMod.pow_card,sub_self]
    obtain ⟨b,hb⟩ := par
    have twelve : (12:ℤ) ∣ (N:ℤ)^2 * total N m := by
      refine ⟨(N:ℤ)*t-b,?_⟩
      linear_combination identity - 6*hb
    have six : (N:ℤ) ∣ 6*squareMoment N m := by
      refine ⟨12*t+6*L-(N:ℤ)*total N m,?_⟩
      linear_combination identity
    have c6 : Nat.Coprime N 6 := cop.of_dvd_right (by decide : 6 ∣ 12)
    have c12 : IsCoprime (12:ℤ) ((N:ℤ)^2) := (cop.symm.isCoprime).pow_right
    exact ⟨c12.dvd_of_dvd_mul_left twelve,c6.isCoprime.dvd_of_dvd_mul_left six⟩

end OggCES.J1.Yang

