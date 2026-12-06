import OggCES.GammaOneFullYangDivisorCoordinates

/-! # Enumerating the rows and columns of the full integer divisor matrix -/

noncomputable section
namespace OggCES.J1.Cuspidal

variable {N : ℕ} [NeZero N]

/-- The rational number a/N, reduced, for an integer in the half-interval. -/
def reducedCuspLabel (a : ℕ) (small : 2*a < N) : SignedCuspLabel N := by
  let g := a.gcd N
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have da : g ∣ a := Nat.gcd_dvd_left .. 
  have dn : g ∣ N := Nat.gcd_dvd_right ..
  refine ⟨N/g,Nat.div_dvd_of_dvd dn,a/g,?_,Nat.coprime_div_gcd_div_gcd gp⟩
  apply (Nat.mul_lt_mul_right gp).mp
  rwa [Nat.mul_assoc,Nat.div_mul_cancel da,Nat.div_mul_cancel dn]

theorem reducedCuspLabel_code (a : ℕ) (small : 2*a < N) : (reducedCuspLabel a small).code = a := by
  let g := a.gcd N
  have dn : g ∣ N := Nat.gcd_dvd_right .. 
  have dp : 0 < N/g := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) dn) (Nat.gcd_pos_of_pos_right _ (NeZero.pos N))
  have scale : N/(N/g) = g := (congrArg (· / (N/g)) (Nat.div_mul_cancel dn).symm).trans (Nat.mul_div_cancel_left _ dp)
  change (a/g)*(N/(N/g))=a
  rw [scale,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]

private theorem code_lt (l : SignedCuspLabel N) : 2*l.code < N := by
  have dp : 0 < l.denominator := by have := l.small; omega
  have h := Nat.mul_lt_mul_of_pos_right l.small (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) l.dvd_level) dp)
  rw [Nat.mul_assoc,Nat.mul_div_cancel' l.dvd_level] at h
  exact h

private theorem eq_of_code {l k : SignedCuspLabel N} (e : l.code = k.code) : l=k := by
  apply SignedCuspLabel.index_injective
  by_cases z : l.code=0 <;> simp [SignedCuspLabel.index,← e,z]

private theorem code_infinity (large : 5 ≤ N) : (infinityLabel large).code = 1 := by
  change 1*(N/N) = 1
  rw [one_mul,Nat.div_self (NeZero.pos N)]

/-- Code zero represents the Fricke orbit. Positive indices start at code two,
since code one denotes the omitted rational cusp at infinity. -/
def matrixLabel (large : 5 ≤ N) (i : Fin ((N-1)/2)) : OtherCuspLabel large := by
  let a := if i.val=0 then 0 else i.val+1
  have bound : 2*a < N := by dsimp [a]; split <;> omega
  refine ⟨reducedCuspLabel a bound,fun e ↦ ?_⟩
  have bad := (reducedCuspLabel_code a bound).symm.trans ((congrArg SignedCuspLabel.code e).trans (code_infinity large))
  dsimp [a] at bad
  split at bad <;> omega

private theorem matrixLabel_code (large : 5 ≤ N) (i : Fin ((N-1)/2)) :
    (matrixLabel large i).val.code = if i.val=0 then 0 else i.val+1 := reducedCuspLabel_code _ (by split <;> omega)

theorem matrixLabel_bijective (large : 5 ≤ N) : Function.Bijective (matrixLabel large) := by
  constructor
  · intro i j eqn
    have t := congrArg (fun l : OtherCuspLabel large ↦ l.val.code) eqn
    rw [matrixLabel_code,matrixLabel_code] at t
    apply Fin.ext
    split at t <;> split at t <;> omega
  · intro l
    have ne : l.val.code ≠ 1 := fun h ↦ l.property (eq_of_code (h.trans (code_infinity large).symm))
    have bound := code_lt l.val
    let j : Fin ((N-1)/2) := ⟨l.val.code-1,by omega⟩
    refine ⟨j,Subtype.ext (eq_of_code ?_)⟩
    rw [matrixLabel_code]
    dsimp [j]
    split <;> omega

/-- The basis index i in Fin n corresponds to the exponent numbered i+1. -/
def matrixExponentIndex (N : ℕ) : Fin ((N-1)/2) ≃ {g : ℕ // g ∈ indices N} where
  toFun i := ⟨i.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  invFun g := ⟨g.val-1,by have := Finset.mem_Icc.mp (show g.val ∈ Finset.Icc 1 ((N-1)/2) from g.property); omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv g := Subtype.ext (by
    change g.val-1+1 = g.val
    have := Finset.mem_Icc.mp (show g.val ∈ Finset.Icc 1 ((N-1)/2) from g.property)
    omega)

end OggCES.J1.Cuspidal

