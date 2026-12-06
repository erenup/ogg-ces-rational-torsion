import OggCES.GammaOneShiftedPrimeCharacter
import OggCES.GammaOnePrimeGenus
import Mathlib.GroupTheory.Transfer

/-! # A congruence period for the root character in the characteristic of the level -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open CongruenceSubgroup ModularGroup Matrix OggCES.J0 OggCES.J1.Dilation
open scoped MatrixGroups Pointwise

variable {p : ℕ} [Fact p.Prime]
local notation "G" => SL(2,ℤ)

/-- The divided-coordinate group at prime level has the same index as Γ₁(p). -/
theorem shifted_prime_index (large : 5 ≤ p) : (shiftedGammaOne p 1).index = p^2-1 := by
  have conjugate : shiftedGammaOne p 1 = (Gamma1 p).comap (MulAut.conj S).toMonoidHom := by
    ext g
    change g ∈ shiftedGammaOne p 1 ↔ S*g*S⁻¹ ∈ Gamma1 p
    rw [shifted_entries (Fact.out : p.Prime).pos,gammaOne_entries]
    have entries : (S*g*S⁻¹).val = !![g 1 1,-g 1 0; -g 0 1,g 0 0] := by
      have sinv : (S⁻¹).val = !![0,1;-1,0] := by decide
      change (!![0,-1;1,0]*g.val)*(S⁻¹).val = _
      rw [sinv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] <;> simp
    change _ ↔ (p : ℤ) ∣ (S*g*S⁻¹).val 0 0 - 1 ∧ (p : ℤ) ∣ (S*g*S⁻¹).val 1 1 - 1 ∧
      (p : ℤ) ∣ (S*g*S⁻¹).val 1 0
    rw [entries]
    simp [and_left_comm]
  rw [conjugate,Subgroup.index_comap_of_surjective _ (MulAut.conj S).surjective,
    ← two_mul_index_gamma1_sup_zpowers_neg_one p (by omega)]
  exact Cuspidal.prime_projective_index p large

/-- On a sufficiently deep principal subgroup all factors in the transfer of
the character agree. The index p²−1 is prime to p, so the original character
is trivial there. No bound on the periods of the individual defects is needed. -/
theorem level_prime_period_of_differences {a : ℕ} (large : 5 ≤ p)
    (H : Subgroup G) [H.FiniteIndex] (incl : Gamma p ≤ H) (cop : p.Coprime H.index)
    (χ : H →* rootsOfUnity (p^a) ℂ)
    (period : ∀ d : G, ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t →
      conjugationDifference (χ.comp (Subgroup.inclusion incl)) d k = 1) :
    ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t → χ (Subgroup.inclusion incl k) = 1 := by
  classical
  let _ := H.fintypeQuotientOfFiniteIndex
  let V : H.LeftTransversal := default
  let r (q : G ⧸ H) : G := V.2.leftQuotientEquiv q
  choose m hm law using fun q : G ⧸ H => period (r q)⁻¹
  let t := ∏ q, m q
  have pos : 0<t := Finset.prod_pos (fun q _ => hm q)
  let τ := MonoidHom.transfer χ
  let ψ := τ.comp (Gamma p).subtype
  have inv : Invariant ψ := by
    intro d k
    change τ (d*k.val*d⁻¹) = τ k.val
    rw [map_mul,map_mul,map_inv,mul_inv_cancel_comm]
  have killed := invariant_large_prime_trivial (a:=a) large (Fact.out : p.Prime) large ψ inv
    (fun k => Subtype.ext ((mem_rootsOfUnity (p^a) _).mp (ψ k).property))
  refine ⟨t,pos,fun k hk => ?_⟩
  let h := Subgroup.inclusion incl k
  have fixes (g : G) (hg : g ∈ Gamma p) (q : G ⧸ H) : g • q = q := by
    induction q using Quotient.inductionOn' with
    | _ b =>
      rw [MulAction.Quotient.smul_mk]
      apply QuotientGroup.eq.mpr
      have mem := (Gamma_normal p).conj_mem _ ((Gamma p).inv_mem hg) b⁻¹
      change (g*b)⁻¹*b ∈ H
      simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc] using incl mem
  have branch (q : G ⧸ H) :
      (r q)⁻¹ * ((k.val • V).2.leftQuotientEquiv q : G) = (r q)⁻¹*k.val*((r q)⁻¹)⁻¹ := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul,fixes _ ((Gamma p).inv_mem k.property)]
    simp only [smul_eq_mul,inv_inv,mul_assoc,r]
  have one (q : G ⧸ H) :
      χ ⟨(r q)⁻¹*k.val*((r q)⁻¹)⁻¹,incl ((Gamma_normal p).conj_mem _ k.property (r q)⁻¹)⟩ = χ h := by
    exact div_eq_one.mp (law q k (TraceCongruence.gamma_anti
      (Finset.dvd_prod_of_mem m (Finset.mem_univ q)) hk))
  have compute : τ k.val = (χ h)^H.index := by
    rw [show τ k.val = _ from MonoidHom.transfer_def χ V k.val]
    unfold Subgroup.leftTransversals.diff
    calc
      _ = ∏ _q : G ⧸ H, χ h := by
        apply Finset.prod_congr rfl
        intro q _
        exact (congrArg χ (Subtype.ext (branch q))).trans (one q)
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card]; rfl
  have kill : τ k.val = 1 := DFunLike.congr_fun killed k
  exact (pow_eq_one_iff_of_coprime (cop.pow_left a)).mp
    ⟨Subtype.ext ((mem_rootsOfUnity (p^a) _).mp (χ h).property),compute.symm.trans kill⟩

end OggCES.J1.PrincipalCharacter

