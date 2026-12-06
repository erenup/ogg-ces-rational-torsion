import OggCES.ModularEquationDegree

/-! Indices of the two projections at primes dividing the level. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open Matrix UpperHalfPlane CongruenceSubgroup Function GoodHecke
open scoped MatrixGroups

variable {N r : ℕ} [Fact r.Prime] (hn : 0 < N) (bad : r ∣ N)

def matrix (N : ℕ) (j : ZMod r) : group N :=
  let a : SL(2,ℤ) := ⟨!![1,0;(N:ℤ)*j.val,1],by simp [Matrix.det_fin_two_of]⟩
  ⟨a,lower_iff.mpr ⟨(j.val : ℤ),rfl⟩⟩

private theorem bottom {a : group N} : ∃ k : ℤ, a.val 1 0 = N*k := lower_iff.mp a.property

include bad in
private theorem unit_corner (a : group N) : (a.val 1 1 : ZMod r) ≠ 0 := by
  obtain ⟨k,hk⟩ := bottom (a := a)
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  have det := a.val.property
  rw [Matrix.det_fin_two,hk] at det
  have d := congrArg (Int.castRingHom (ZMod r)) det
  simp only [map_sub,map_mul,Int.coe_castRingHom,Int.cast_natCast,hn0,zero_mul,mul_zero,sub_zero,Int.cast_one] at d
  exact right_ne_zero_of_mul_eq_one d

include hn in
theorem matrix_eq_coset (a : group N) (j : ZMod r) (k : ℤ) (hk : a.val 1 0 = N*k) :
    coset (r := r) a = coset (matrix N j) ↔ (k : ZMod r) = a.val 1 1 * j := by
  rw [coset,coset,QuotientGroup.eq,inv_inv]
  change (a.val * (matrix N j).val⁻¹) ∈ Gamma0 (r*N) ↔ _
  rw [lower_iff,Nat.cast_mul]
  change (r:ℤ)*N ∣ (a.val.val * (matrix N j).val⁻¹.val) 1 0 ↔ _
  rw [(Matrix.two_mul_expl _ _).2.2.1,Matrix.SpecialLinearGroup.SL2_inv_expl]
  change (r:ℤ)*N ∣ a.val 1 0 * 1 + a.val 1 1 * -((N:ℤ)*j.val) ↔ _
  rw [hk,show (N:ℤ)*k*1 + a.val 1 1 * -(N*j.val) = (k-a.val 1 1*j.val)*N by ring]
  rw [mul_dvd_mul_iff_right (show (N:ℤ) ≠ 0 by exact_mod_cast hn.ne'),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero]

include hn bad in
def representatives : ZMod r ≃ cosets N r :=
  Equiv.ofBijective (fun j ↦ coset (matrix N j)) ⟨by
    intro i j eq
    have e := (matrix_eq_coset hn (matrix N i) j i.val rfl).mp eq
    change ((i.val : ℤ) : ZMod r) = ((1 : ℤ) : ZMod r) * j at e
    simpa using e,by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      let a := g⁻¹
      obtain ⟨k,hk⟩ := bottom (a := a)
      let j := (k : ZMod r) / a.val 1 1
      have e := (matrix_eq_coset hn a j k hk).mpr (by
        symm
        exact mul_div_cancel₀ _ (unit_corner bad a))
      exact ⟨j,e.symm.trans (by simp [a,coset])⟩⟩

include hn bad in
theorem relative_index : (Gamma0 (r*N)).relIndex (Gamma0 N) = r := by
  change Nat.card (cosets N r) = _
  rw [← Nat.card_congr (representatives hn bad),Nat.card_eq_fintype_card,ZMod.card]

attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower GlobalTate.finiteField

open GlobalTate in
include bad in
theorem relative_field_degree [NeZero N] :
    let hb := Nat.mul_ne_zero (Fact.out : r.Prime).ne_zero hn.ne'
    letI := (Forgetful.inclusion hn.ne' hb (dvd_mul_left N r)).toAlgebra
    Module.finrank (field ℚ N hn.ne') (field ℚ (r*N) hb) = r := by
  let hp := (Fact.out : r.Prime).pos
  let hb := Nat.mul_ne_zero hp.ne' hn.ne'
  let : NeZero (r*N) := ⟨hb⟩
  let A := field ℚ N hn.ne'
  let B := field ℚ (r*N) hb
  let := (Forgetful.inclusion hn.ne' hb (dvd_mul_left N r)).toAlgebra
  let : IsScalarTower (RatFunc ℚ) A B := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦
    (Forgetful.rational_compat hn.ne' hb (dvd_mul_left N r) x).symm)
  have d := Module.finrank_mul_finrank (RatFunc ℚ) A B
  rw [ModularEquation.rational_field_degree hn,ModularEquation.rational_field_degree (Nat.mul_pos hp hn)] at d
  have incl : Gamma0 (r*N) ≤ Gamma0 N := fun _ hg ↦
    GoodHecke.lower_iff.mpr ((show (N : ℤ) ∣ (r*N : ℕ) by exact_mod_cast dvd_mul_left N r).trans
      (GoodHecke.lower_iff.mp hg))
  have ind := Subgroup.relIndex_mul_index incl
  rw [relative_index hn bad,mul_comm] at ind
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (d.trans ind.symm)

end OggCES.J0.BadHecke
