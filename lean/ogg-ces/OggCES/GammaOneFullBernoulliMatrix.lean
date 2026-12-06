import OggCES.GammaOneYangIntegralBasis
import OggCES.GammaOneMatrixIndex
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # An explicit square integer presentation of the full rational cuspidal class group -/

noncomputable section
namespace OggCES.J1.Cuspidal

open Matrix OggCES.J1.Yang
variable {N : ℕ} [NeZero N]
local notation "I" => {g : ℕ // g ∈ indices N}
local notation "T" => Fin ((N-1)/2)

private def rowNumerator (cop : N.Coprime 12) (d : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  let b (j : ℕ) := bernoulliNumerator d (((j:ℤ)*x)%(d:ℤ)).toNat
  if i=1 then b 1*(12*(N:ℤ)) else b i - b 1*(basisCorrection cop i:ℤ)

omit [NeZero N] in
private theorem cuspNumerator_row (cop : N.Coprime 12) (d : ℕ) (x : ℤ) (one : 1 ∈ indices N) (i : I) :
    cuspNumerator N d x (appendixRow cop i.val) = rowNumerator cop d x i.val := by
  let b (j : ℕ) := bernoulliNumerator d (((j:ℤ)*x)%(d:ℤ)).toNat
  have delta (j : ℕ) (mem : j ∈ indices N) (v : ℤ) :
      (∑ k ∈ indices N, b k*(if k=j then v else 0)) = b j*v := by simp [mul_ite,mem]
  change (∑ k ∈ indices N, b k*appendixRow cop i.val k) = _
  by_cases e : i.val=1
  · simp only [appendixRow,rowNumerator,if_pos e,delta 1 one,b]
  · simp only [appendixRow,rowNumerator,if_neg e,mul_sub,Finset.sum_sub_distrib]
    rw [delta _ i.property,delta 1 one,mul_one]

/-- Columns are the integral exponent basis, indexed by g−1. Rows are indexed
by the reduced fractions a/N for a=0,2,3,…,(N−1)/2. -/
def fullBernoulliMatrix (large : 5 ≤ N) (cop : N.Coprime 12) : Matrix T T ℤ := fun i j ↦
  let l := (matrixLabel large i).val
  rowNumerator cop l.denominator l.numerator (j.val+1) / (12*(l.denominator:ℤ))

private theorem matrix_of_values {n : ℕ} (f : (Fin n → ℤ) →+ (Fin n → ℤ)) (M : Matrix (Fin n) (Fin n) ℤ)
    (vals : ∀ i j, f (Pi.single j 1) i = M i j) : f = M.mulVecLin.toAddMonoidHom := by
  ext j i
  change f (Pi.single j 1) i = (M *ᵥ (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one]
  exact vals i j

/-- The actual rational cuspidal class group is the integer cokernel
of the explicit square Bernoulli matrix. -/
def fullBernoulliMatrixEquiv (large : 5 ≤ N) (odd : Odd N) (cop : N.Coprime 12) :
    rationalCuspidalClasses N ≃+ (T → ℤ) ⧸ (fullBernoulliMatrix large cop).mulVecLin.toAddMonoidHom.range := by
  have one : 1 ∈ indices N := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  let out := Equiv.ofBijective (matrixLabel large) (matrixLabel_bijective large)
  let E := AddEquiv.arrowCongr out.symm (AddEquiv.refl ℤ)
  let input := matrixExponentIndex N
  let V := AddEquiv.arrowCongr input (AddEquiv.refl ℤ)
  let A := (appendixBasisMap cop one).comp V.toAddMonoidHom
  let f := E.toAddMonoidHom.comp ((fullYangOrders large odd).comp A)
  have onto : Function.Surjective A := (appendixBasisMap_bijective cop (NeZero.pos N) one).2.comp V.surjective
  have values (i j : T) : f (Pi.single j 1) i = fullBernoulliMatrix large cop i j := by
    have coord : V (Pi.single j 1) = Pi.single (input j) 1 := by
      funext k
      obtain ⟨r,rfl⟩ := input.surjective k
      change (Pi.single j (1:ℤ) : T → ℤ) (input.symm (input r)) = (Pi.single (input j) 1 : I → ℤ) (input r)
      rw [Equiv.symm_apply_apply]
      by_cases eqn : r=j
      · subst r
        rw [Pi.single_eq_same,Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne eqn,Pi.single_eq_of_ne (input.injective.ne eqn)]
    let m := A (Pi.single j 1)
    have coeff : m.val = appendixRow cop (input j).val := by
      change (appendixBasisMap cop one (V (Pi.single j 1))).val = _
      rw [coord,appendixBasisMap_single]
    let l := (matrixLabel large i).val
    have order := fullYangOrders_entry large odd m (matrixLabel large i)
    change 12*(l.denominator:ℤ)*f (Pi.single j 1) i = cuspNumerator N l.denominator l.numerator m.val at order
    rw [coeff,cuspNumerator_row cop _ _ one] at order
    have dp : 0 < l.denominator := by have := l.small; omega
    have nz := mul_ne_zero (by decide : (12:ℤ) ≠ 0) (Int.natCast_ne_zero.mpr dp.ne')
    change f (Pi.single j 1) i = rowNumerator cop l.denominator l.numerator (input j).val / (12*(l.denominator:ℤ))
    rw [← order,Int.mul_ediv_cancel_left _ nz]
  have eqn := matrix_of_values f _ values
  refine (fullYangCuspidalEquiv large odd cop).trans (QuotientAddGroup.congr _ _ E ?_)
  rw [← eqn]
  ext v
  constructor
  · rintro ⟨_,⟨m,rfl⟩,rfl⟩
    obtain ⟨t,rfl⟩ := onto m
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,⟨A t,rfl⟩,rfl⟩

end OggCES.J1.Cuspidal

