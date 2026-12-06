import OggCES.GammaOneSquareCuspLabels
import OggCES.GammaOneAppendixBernoulliCoordinates

/-! # Comparing the integral computations with the actual geometric divisor map -/

noncomputable section
namespace OggCES.J1.Cuspidal

open OggCES.J1.Yang

/-- The appendix's cleared equations on the Fricke orbit and all intermediate orbits. -/
def squareOrderSystem (p : ℕ) (m : ℕ → ℤ) (v : Fin ((p+1)/2) → ℤ) : Prop :=
  ∀ i, if i.val=0 then sumTo m ((p^2-1)/2) = 12*v i
    else numerator ((p^2-1)/2) m p i.val = (12*(p:ℤ))*v i

private theorem supported_exponents {N : ℕ} (m : ℕ → ℤ) (hm : YangLattice N m) :
    ∃ b : exponentLattice N, ∀ i ∈ indices N, b.val i = m i := by
  classical
  let f (i : ℕ) := if i ∈ indices N then m i else 0
  have same (w : ℕ → ℤ) : moment N w f = moment N w m :=
    Finset.sum_congr rfl (fun i hi ↦ by simp [f,hi])
  exact ⟨⟨f,⟨by simpa only [YangLattice,total,squareMoment,same] using hm,fun i hi ↦ if_neg hi⟩⟩,
    fun i hi ↦ if_pos hi⟩

/-- At a prime square, the projected lattice in the actual Jacobian is exactly
the set computed by the integer equations of the appendix. -/
theorem mem_squareYangOrders {p : ℕ} [NeZero (p^2)] (hp : p.Prime) (big : 5 ≤ p) (odd : Odd (p^2))
    (v : Fin ((p+1)/2) → ℤ) :
    v ∈ (labeledYangOrders odd (squareCuspLabel hp big)).range ↔
      ∃ m : ℕ → ℤ, admissible (p^2) ((p^2-1)/2) m ∧ squareOrderSystem p m v := by
  have large : 5 ≤ p^2 := by nlinarith
  rw [mem_labeledYangOrders large]
  let L := squareCuspLabel hp big
  have equations (m : ℕ → ℤ) : (∀ i, 12*((L i).val.denominator:ℤ)*v i =
      cuspNumerator (p^2) (L i).val.denominator (L i).val.numerator m) ↔ squareOrderSystem p m v := by
    unfold squareOrderSystem
    apply forall_congr'
    intro i
    dsimp only [L]
    rw [squareCuspLabel_denominator,squareCuspLabel_numerator,← numerator_eq_cuspNumerator]
    by_cases z : i.val=0
    · simp [z,numerator_zero_one,eq_comm]
    · simp only [if_neg z]
      exact eq_comm
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b.val,(admissible_iff_yangLattice _ _).mpr b.property.1,(equations _).mp h⟩
  · rintro ⟨m,admiss,sys⟩
    obtain ⟨b,same⟩ := supported_exponents m ((admissible_iff_yangLattice _ _).mp admiss)
    refine ⟨b,fun i ↦ ((equations _).mpr sys i).trans ?_⟩
    apply Finset.sum_congr rfl
    intro g hg
    rw [same g hg]

end OggCES.J1.Cuspidal

