import OggCES.DyadicModularCharacter
import OggCES.DyadicCharacterUniversality
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Character values on the elliptic matrices of trace zero -/

namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

/-- A trace-zero integral modular matrix has odd quartic exponent, hence sign −1. -/
theorem sign_of_trace_zero (K : Type*) [CommRing K] {g : SL(2,ℤ)} (trace : g.val.trace=0) :
    signCharacter K g = -1 := by
  have cases4 : ∀ a b c d : ZMod 4, a*d-b*c=1 → a+d=0 → (quarticFormula a b c d).val%2=1 := by decide
  have det := congrArg (Int.cast (R:=ZMod 4)) ((det_fin_two g.val).symm.trans g.property)
  have tr := congrArg (Int.cast (R:=ZMod 4)) ((trace_fin_two g.val).symm.trans trace)
  have rem : (quarticExponent g).val % 2 = 1 := cases4 _ _ _ _ (by simpa using det) (by simpa using tr)
  change (-1:Kˣ)^(quarticExponent g).val = -1
  rw [pow_eq_pow_mod _ (by simp : (-1:Kˣ)^2=1),rem,pow_one]

/-- Euler's criterion evaluates the quadratic character at either square root
of −1 modulo a prime p congruent to one modulo four. -/
theorem legendre_at_root {p : ℕ} [Fact p.Prime] (split : p%4=1) (a : ℤ) (root : (a:ZMod p)^2 = -1) :
    legendreSym p a = (-1:ℤ)^((p-1)/4) := by
  have pp : p.Prime := Fact.out
  let : Fact (2<p) := ⟨by have := pp.two_le; omega⟩
  have ne : (a:ZMod p) ≠ 0 := by intro h; simp [h] at root
  have modp : (legendreSym p a : ZMod p) = (-1 : ZMod p)^((p-1)/4) := by
    rw [legendreSym.eq_pow,show p/2 = 2*((p-1)/4) by omega,pow_mul,root]
  have rhs : ((-1:ℤ)^((p-1)/4))^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  have same : (legendreSym p a : ZMod p) = (((-1:ℤ)^((p-1)/4):ℤ):ZMod p) := by simpa using modp
  rcases legendreSym.eq_one_or_neg_one p ne with h | h <;> rcases sq_eq_one_iff.mp rhs with e | e
  · exact h.trans e.symm
  · rw [h,e] at same
    exact (ZMod.neg_one_ne_one (by simpa using same.symm)).elim
  · rw [h,e] at same
    exact (ZMod.neg_one_ne_one (by simpa using same)).elim
  · exact h.trans e.symm

/-- For every elliptic matrix at level N, the value of each quadratic
Dirichlet factor is independent of the chosen elliptic point. -/
theorem legendre_at_elliptic {N p : ℕ} [Fact p.Prime] (dp : p∣N) (split : p%4=1)
    (g : Gamma0 N) (trace : g.val.val.trace=0) :
    legendreSym p (g.val 1 1) = (-1:ℤ)^((p-1)/4) := by
  have c0 : (g.val 1 0 : ZMod p) = 0 := by
    simpa only [map_intCast,map_zero] using congrArg (ZMod.castHom dp (ZMod p)) (Gamma0_mem.mp g.property)
  have det := congrArg (Int.cast (R:=ZMod p)) ((det_fin_two g.val.val).symm.trans g.val.property)
  have ad : (g.val 0 0 : ZMod p)*(g.val 1 1 : ZMod p)=1 := by simpa [c0] using det
  have t := congrArg (Int.cast (R:=ZMod p)) ((trace_fin_two g.val.val).symm.trans trace)
  have tr : (g.val 0 0 : ZMod p)+(g.val 1 1 : ZMod p)=0 := by simpa using t
  apply legendre_at_root split
  linear_combination (g.val 1 1 : ZMod p)*tr-ad

end OggCES.J0.DyadicCharacter

