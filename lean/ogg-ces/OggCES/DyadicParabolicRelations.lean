import OggCES.GammaZeroParabolicCharacters
import OggCES.DyadicCharacterUniversality
import Mathlib.Data.Nat.Factorization.Basic

/-! # Parabolic relations for two-primary characters at an odd level

A simultaneous pair of odd powers of the two elementary unipotents
is supported at the two-part of the chosen congruence period. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

private theorem eq_at_product {N a b : ℕ} (cop : a.Coprime b) {g h : Gamma0 N}
    (x : reduceOn N a g = reduceOn N a h) (y : reduceOn N b g = reduceOn N b h) :
    reduceOn N (a*b) g = reduceOn N (a*b) h := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have div {n : ℕ} (e : reduceOn N n g = reduceOn N n h) : (n:ℤ) ∣ g.val i j - h.val i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,sub_eq_zero]
    exact congrArg (fun z : SL(2,ZMod n) ↦ z i j) e
  change (g.val i j : ZMod (a*b)) = (h.val i j : ZMod (a*b))
  apply sub_eq_zero.mp
  rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul]
  exact cop.isCoprime.mul_dvd (div x) (div y)

private theorem supported_exponent {N b : ℕ} (odd : Odd N) (ob : Odd b) (e : ℕ) :
    ∃ s : ℕ, Odd s ∧ ((N*s:ℕ) : ZMod (2^e)) = 1 ∧ ((N*s:ℕ) : ZMod b) = 0 := by
  let a := 2^(e+1)
  have cop : (N*b).Coprime a := (odd.mul ob).coprime_two_right.pow_right _
  obtain ⟨t,bt,one⟩ := Nat.chineseRemainder cop 0 1
  have nt := (dvd_mul_right N b).trans (Nat.modEq_zero_iff_dvd.mp bt)
  obtain ⟨s,ts⟩ := nt
  have smaller {n : ℕ} (h : n ∣ a) : (t : ZMod n) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff t 1 n).mpr (one.of_dvd h)
  have ot := ZMod.natCast_eq_one_iff_odd.mp (smaller (by dsimp [a]; exact dvd_pow_self 2 (Nat.succ_ne_zero e)))
  refine ⟨s,ot.of_dvd_nat (ts ▸ dvd_mul_left s N),ts ▸ smaller (by dsimp [a]; exact pow_dvd_pow _ (by omega)),?_⟩
  rw [← ts,ZMod.natCast_eq_zero_iff]
  exact (dvd_mul_left b N).trans (Nat.modEq_zero_iff_dvd.mp bt)

private def U (N s : ℕ) := translation N ^ (N*s)
private def V (N s : ℕ) := lowerUnipotent N (Multiplicative.ofAdd (-(s:ℤ)))
private def W (N s : ℕ) := U N s * V N s * U N s

private theorem reduced_U (N s n : ℕ) :
    (reduceOn N n (U N s)).val = !![1,((N*s:ℕ):ZMod n);0,1] := by
  ext i j
  change (((T^(N*s)).val i j : ℤ) : ZMod n) = _
  rw [← zpow_natCast,coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp

private theorem reduced_V (N s n : ℕ) :
    (reduceOn N n (V N s)).val = !![1,0;-((N*s:ℕ):ZMod n),1] := by
  ext i j
  change ((!![1,0;(N:ℤ)*(-(s:ℤ)),1] i j : ℤ) : ZMod n) = _
  fin_cases i <;> fin_cases j <;> simp

private theorem residue_relations (N s n : ℕ)
    (sel : ((N*s:ℕ):ZMod n) = 0 ∨ ((N*s:ℕ):ZMod n) = 1) :
    reduceOn N n (W N s * U N s) = reduceOn N n (V N s * W N s) ∧
      reduceOn N n ((W N s)^4) = reduceOn N n 1 := by
  let R := Matrix.SpecialLinearGroup.coeMonoidHom.comp (reduceOn N n)
  have hu : R (U N s) = !![1,((N*s:ℕ):ZMod n);0,1] := reduced_U N s n
  have hv : R (V N s) = !![1,0;-((N*s:ℕ):ZMod n),1] := reduced_V N s n
  have rel : R (W N s * U N s) = R (V N s * W N s) ∧ R ((W N s)^4) = R 1 := by
    simp only [W,map_mul,map_pow,map_one,hu,hv]
    rcases sel with val | val <;> rw [val] <;>
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,pow_succ,Matrix.one_apply]
  exact ⟨Subtype.ext rel.1,Subtype.ext rel.2⟩

/-- The two odd powers are conjugate in the finite quotient. Their common
image in any abelian quotient has order dividing twelve. -/
theorem dyadic_parabolic_relations {N m : ℕ} {G : Type*} [CommGroup G]
    (odd : Odd N) (mp : 0 < m) (χ : Gamma0 N →* G) (period : CongruenceAt m χ) :
    ∃ s : ℕ, Odd s ∧ χ (translation N)^(N*s) = (χ (lowerGenerator N)^s)⁻¹ ∧
      (χ (translation N)^(N*s))^12 = 1 := by
  obtain ⟨e,b,ob,hm⟩ := Nat.exists_eq_two_pow_mul_odd mp.ne'
  obtain ⟨s,os,ha,hb⟩ := supported_exponent odd ob e
  have cop : (2^e).Coprime b := ob.coprime_two_left.pow_left _
  have x := residue_relations N s (2^e) (Or.inr ha)
  have y := residue_relations N s b (Or.inl hb)
  have eqn := period.eq_of_reduce_eq (hm ▸ eq_at_product cop x.1 y.1)
  have four := period.eq_of_reduce_eq (hm ▸ eq_at_product cop x.2 y.2)
  rw [map_mul,map_mul,mul_comm (χ (V N s))] at eqn
  have ev := mul_left_cancel eqn
  have low : V N s = (lowerGenerator N ^ s)⁻¹ := by
    rw [lowerGenerator,← map_pow,← map_inv]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  refine ⟨s,os,?_,?_⟩
  · simpa only [U,low,map_pow,map_inv] using ev
  · rw [map_one,map_pow,W,map_mul,map_mul,← ev] at four
    rw [← map_pow]
    change (χ (U N s))^12=1
    simpa only [← pow_two,← pow_succ,← pow_mul] using four

/-- In a two-primary character the value of T has fourth power one. If
T is killed, the lower unipotent of width N is killed as well. -/
theorem dyadic_parabolic_constraints {N m k : ℕ} {G : Type*} [CommGroup G]
    (odd : Odd N) (mp : 0 < m) (χ : Gamma0 N →* G) (period : CongruenceAt m χ)
    (kill : ∀ g, (χ g)^(2^k)=1) :
    (χ (translation N))^4=1 ∧ (χ (translation N)=1 → χ (lowerGenerator N)=1) := by
  obtain ⟨s,os,rel,twelve⟩ := dyadic_parabolic_relations odd mp χ period
  let x := χ (translation N)
  have cop : (N*s*3).Coprime (2^k) := ((odd.mul os).mul (by decide : Odd 3)).coprime_two_right.pow_right k
  have first : (x^4)^(N*s*3)=1 := by
    rw [← pow_mul,show 4*(N*s*3)=N*s*12 by ring,pow_mul]
    exact twelve
  have second : (x^4)^(2^k)=1 := by rw [pow_right_comm,kill,one_pow]
  refine ⟨orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one first) (orderOf_dvd_of_pow_eq_one second)),?_⟩
  intro trivial
  rw [trivial,one_pow,eq_inv_iff_mul_eq_one,one_mul] at rel
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (os.coprime_two_right.pow_right k)
    (orderOf_dvd_of_pow_eq_one rel) (orderOf_dvd_of_pow_eq_one (kill _)))

end OggCES.J0.DyadicCharacter

