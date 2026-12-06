import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Module

/-! # Torsion in the kernel of reduction over the unramified p-adic integers

The integral quadratic part of the group law contributes a factor
`n.choose 2` to multiplication by n. For n an odd prime this is
divisible by n. The cubic remainder then cannot cancel the linear term
on the first congruence subgroup. All primes different from the residue
characteristic already act injectively by the linear term.
-/

section
noncomputable section
namespace OggCES.J0.LargePrime

variable {G S : Type*} [AddCommGroup G] [AddCommGroup S]

/-- Integral local coordinates on the reduction kernel. The displayed addition
formula is the Taylor expansion through degree two on each ball of radius r⁻ᵏ.
The zero and pure quadratic terms are determined by the group identity. -/
structure ReductionChart (r : ℕ) [Fact r.Prime] (red : G →+ S) where
  Index : Type
  coord : red.ker → Index → ℤ_[r]
  coord_zero : coord 0 = 0
  separated : ∀ x, coord x = 0 → x = 0
  first_ball : ∀ x i, (r : ℤ_[r]) ∣ coord x i
  quadratic : (Index → ℤ_[r]) →ₗ[ℤ_[r]] (Index → ℤ_[r]) →ₗ[ℤ_[r]] (Index → ℤ_[r])
  add_taylor : ∀ k : ℕ, 0 < k → ∀ (x y : red.ker) (X Y : Index → ℤ_[r]),
    coord x = ((r : ℤ_[r])^k) • X → coord y = ((r : ℤ_[r])^k) • Y →
    ∃ E : Index → ℤ_[r], coord (x+y) = ((r : ℤ_[r])^k) •
      (X + Y + ((r : ℤ_[r])^k) • (quadratic X Y + ((r : ℤ_[r])^k) • E))

namespace ReductionChart

variable {r : ℕ} [Fact r.Prime] {red : G →+ S} (C : ReductionChart r red)

/-- The exact coefficient of the bilinear contribution is the integer
binomial coefficient, obtained by iterating the addition law. -/
theorem nsmul_taylor (k : ℕ) (hk : 0 < k) (x : red.ker) (X : C.Index → ℤ_[r])
    (hx : C.coord x = ((r : ℤ_[r])^k) • X) (n : ℕ) :
    ∃ E : C.Index → ℤ_[r], C.coord (n • x) = ((r : ℤ_[r])^k) •
      ((n : ℤ_[r]) • X + ((r : ℤ_[r])^k) •
        (((n.choose 2 : ℕ) : ℤ_[r]) • C.quadratic X X + ((r : ℤ_[r])^k) • E)) := by
  induction n with
  | zero => exact ⟨0, by simp [C.coord_zero]⟩
  | succ n ih =>
    obtain ⟨E, he⟩ := ih
    let t : ℤ_[r] := (r : ℤ_[r])^k
    let A := ((n.choose 2 : ℕ) : ℤ_[r]) • C.quadratic X X + t • E
    let Z := (n : ℤ_[r]) • X + t • A
    obtain ⟨D,hd⟩ := C.add_taylor k hk (n • x) x Z X he hx
    refine ⟨E + C.quadratic A X + D, ?_⟩
    rw [succ_nsmul, hd]
    change t • (Z + X + t • (C.quadratic Z X + t • D)) = _
    rw [show (n+1).choose 2 = n + n.choose 2 by
      simpa using Nat.choose_succ_succ n 1]
    change _ = t • (((n+1 : ℕ) : ℤ_[r]) • X + t •
      (((n+n.choose 2 : ℕ) : ℤ_[r]) • C.quadratic X X + t • _))
    simp only [Z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Nat.cast_add, Nat.cast_one]
    dsimp only [A]
    module

private theorem primitive_coords {x : red.ker} (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ X : C.Index → ℤ_[r], C.coord x = ((r : ℤ_[r])^k) • X ∧
      ∃ i, PadicInt.toZMod (X i) ≠ 0 := by
  classical
  have existsNz : ∃ i, C.coord x i ≠ 0 := by
    by_contra! h
    exact hx (C.separated x (funext h))
  let P (k : ℕ) := ∃ i, C.coord x i ≠ 0 ∧ (C.coord x i).valuation = k
  have ex : ∃ k, P k := by obtain ⟨i,hi⟩ := existsNz; exact ⟨_,i,hi,rfl⟩
  let k := Nat.find ex
  obtain ⟨j,hj,hk⟩ := Nat.find_spec ex
  change (C.coord x j).valuation = k at hk
  have hkpos : 0 < k := by
    rw [← hk]
    exact (PadicInt.mem_span_pow_iff_le_valuation _ hj 1).mp
      (Ideal.mem_span_singleton.mpr (by simpa using C.first_ball x j))
  have dvd (i : C.Index) : (r : ℤ_[r])^k ∣ C.coord x i := by
    by_cases h : C.coord x i = 0
    · simp [h]
    · exact Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation _ h k).2
        (Nat.find_min' ex ⟨i,h,rfl⟩))
  choose X hX using dvd
  refine ⟨k,hkpos,X,funext hX,j,?_⟩
  have u : X j = ((C.coord x j).unitCoeff hj : ℤ_[r]) := by
    apply mul_left_cancel₀ (pow_ne_zero k (NeZero.ne (r : ℤ_[r])))
    rw [← hX j, mul_comm, ← hk]
    exact PadicInt.unitCoeff_spec hj
  rw [u]
  exact ((C.coord x j).unitCoeff hj).isUnit.map PadicInt.toZMod |>.ne_zero

include C

/-- An allowed prime cannot annihilate a nonzero point in the formal kernel. -/
theorem prime_nsmul_ne {x : red.ker} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime)
    (allowed : Odd r ∨ q ≠ r) : q • x ≠ 0 := by
  intro killed
  obtain ⟨k,hk,X,hX,i,hi⟩ := C.primitive_coords hx
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨E,he⟩ := C.nsmul_taylor (l+1) (by omega) x X hX q
  rw [killed, C.coord_zero] at he
  have eqn := congrFun he.symm i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at eqn
  have nz : (r : ℤ_[r]) ^ (l+1) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have core := (mul_eq_zero.mp eqn).resolve_left nz
  by_cases h : q = r
  · subst q
    have odd := allowed.resolve_right (not_not_intro rfl)
    obtain ⟨d, hd⟩ := hq.dvd_choose_self (k := 2) (by decide) (by
      obtain ⟨m,hm⟩ := odd
      have := hq.two_le
      omega)
    let a : ℤ_[r] := (r : ℤ_[r])^l
    have deeper : (r : ℤ_[r]) * (X i + (r : ℤ_[r])^(l+1) *
        ((d : ℤ_[r]) * C.quadratic X X i + a * E i)) = 0 := by
      rw [← core, hd]
      simp only [Nat.cast_mul, pow_succ, a]
      ring
    have reduced := congrArg PadicInt.toZMod ((mul_eq_zero.mp deeper).resolve_left (NeZero.ne _))
    apply hi
    simpa [pow_succ] using reduced
  · have hq0 : (q : ZMod r) ≠ 0 := by
      intro h0
      apply h
      exact ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp ((ZMod.natCast_eq_zero_iff ..).mp h0)).symm
    have reduced := congrArg PadicInt.toZMod core
    apply hi
    apply (mul_eq_zero.mp _).resolve_left hq0
    simpa [pow_succ] using reduced

/-- At odd reduction primes the full rational torsion injects under reduction.
At the prime two the same holds on prime-to-two torsion. -/
theorem reduction_injective (P : G) (hP : IsOfFinAddOrder P)
    (allowed : Odd r ∨ r.Coprime (addOrderOf P)) (hz : red P = 0) : P = 0 := by
  by_contra hp
  let n := addOrderOf P
  have hn : 0 < n := hP.addOrderOf_pos
  have hn1 : n ≠ 1 := by
    intro h
    have zero := addOrderOf_nsmul_eq_zero P
    change n • P = 0 at zero
    exact hp (by simpa [h] using zero)
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime hn1
  have hd : q ∣ n := Nat.minFac_dvd n
  let x : red.ker := ⟨P,hz⟩
  let y : red.ker := (n/q) • x
  have ny : y ≠ 0 := by
    intro hy
    have annul : (n/q) • P = 0 := congrArg Subtype.val hy
    have less := Nat.div_lt_self hn hq.one_lt
    have pos := Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos
    exact (Nat.not_le_of_gt less) (Nat.le_of_dvd pos (addOrderOf_dvd_of_nsmul_eq_zero annul))
  apply C.prime_nsmul_ne ny hq (allowed.imp_right fun cp eq ↦
    (Nat.Prime.coprime_iff_not_dvd Fact.out).mp cp (eq ▸ hd))
  apply Subtype.ext
  change q • ((n/q) • P) = 0
  rw [← mul_smul, Nat.mul_comm q, Nat.div_mul_cancel hd]
  exact addOrderOf_nsmul_eq_zero _

end ReductionChart

end OggCES.J0.LargePrime
