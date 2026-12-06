import OggCES.GoodHeckeCosets
import OggCES.GammaOneDilationGroup

/-! # The r+1 good-prime cosets for Γ₁(N) -/

noncomputable section
namespace OggCES.J1.GoodHecke

open CongruenceSubgroup Matrix UpperHalfPlane
open OggCES.J0
open scoped MatrixGroups

variable {r N : ℕ} [Fact r.Prime] (cop : r.Coprime N)

abbrev subgroup (N r : ℕ) := Gamma1 N ⊓ Gamma0 r
abbrev Cosets (N r : ℕ) := Gamma1 N ⧸ (Gamma0 r).subgroupOf (Gamma1 N)

private def forget (a : Gamma1 N) : Gamma0 N := ⟨a.val,Gamma1_in_Gamma0 N a.property⟩

def coset (a : Gamma1 N) : Cosets N r := QuotientGroup.mk a⁻¹

include cop in
omit [Fact r.Prime] in
private theorem cosets_agree (a b : Gamma1 N) :
    coset (r := r) a = coset b ↔
      J0.GoodHecke.coset (r := r) (forget a) = J0.GoodHecke.coset (forget b) := by
  rw [coset,coset,J0.GoodHecke.coset,J0.GoodHecke.coset,QuotientGroup.eq,QuotientGroup.eq,
    inv_inv,inv_inv]
  change (a.val * b.val⁻¹ ∈ Gamma0 r) ↔ (a.val * b.val⁻¹ ∈ Gamma0 (r*N))
  have h := J0.GoodHecke.lower_iff.mp (Gamma1_in_Gamma0 N
    (show a.val * b.val⁻¹ ∈ Gamma1 N from mul_mem a.property (inv_mem b.property)))
  rw [J0.GoodHecke.lower_iff,J0.GoodHecke.lower_iff,Nat.cast_mul]
  exact ⟨fun e ↦ cop.isCoprime.mul_dvd e h,fun e ↦ (dvd_mul_right ..).trans e⟩

/-- The Γ₀ coset representatives have diagonal entries congruent to 1 modulo N. -/
def representative (i : Option (ZMod r)) : Gamma1 N :=
  ⟨(J0.GoodHecke.representative cop i).val,by
    cases i with
    | none => exact one_mem _
    | some j =>
      rw [Gamma1_mem]
      change ((1 : ℤ) : ZMod N) = 1 ∧
        ((1 + (N:ℤ) * ((J0.GoodHecke.bezout cop).val.1 + (j.val:ℤ)) : ℤ) : ZMod N) = 1 ∧ ((N : ℤ) : ZMod N) = 0
      simp⟩

set_option maxHeartbeats 1200000 in
/-- The inclusion Γ₁(N) → Γ₀(N) induces a bijection on these right cosets. -/
def representatives : Option (ZMod r) ≃ Cosets N r := by
  let e := J0.GoodHecke.representatives cop
  apply Equiv.ofBijective (fun i ↦ coset (representative cop i))
  constructor
  · intro a b eqn
    apply e.injective
    change J0.GoodHecke.coset (r := r) (J0.GoodHecke.representative cop a) =
      J0.GoodHecke.coset (r := r) (J0.GoodHecke.representative cop b)
    exact (cosets_agree cop (representative cop a) (representative cop b)).mp eqn
  · intro q
    induction q using QuotientGroup.induction_on with
    | _ a =>
      let i := e.symm (J0.GoodHecke.coset (r := r) (forget a⁻¹))
      refine ⟨i,?_⟩
      have eqn : coset (r := r) (representative cop i) = coset a⁻¹ :=
        (cosets_agree cop (representative cop i) a⁻¹).mpr
          (show e i = J0.GoodHecke.coset (r := r) (forget a⁻¹) from e.apply_symm_apply _)
      simpa only [coset,inv_inv] using eqn

include cop in
theorem relative_index : (subgroup N r).relIndex (Gamma1 N) = r+1 := by
  have same : (subgroup N r).subgroupOf (Gamma1 N) = (Gamma0 r).subgroupOf (Gamma1 N) := by
    ext a
    exact and_iff_right a.property
  change ((subgroup N r).subgroupOf (Gamma1 N)).index = _
  rw [same]
  change Nat.card (Cosets N r) = _
  rw [← Nat.card_congr (representatives cop),Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]

/-- The determinant-one correction appearing in the non-diagonal branches. -/
def correction : SL(2,ℤ) :=
  ⟨!![r,(J0.GoodHecke.bezout cop).val.1;N,(J0.GoodHecke.bezout cop).val.2],by
    rw [Matrix.det_fin_two_of,mul_comm (J0.GoodHecke.bezout cop).val.1]
    exact (J0.GoodHecke.bezout cop).property⟩

omit [Fact r.Prime] in
theorem correction_mem : correction cop ∈ Gamma0 N := J0.GoodHecke.lower_iff.mpr (dvd_refl _)

omit [Fact r.Prime] in
theorem correction_topLeft : (((correction cop) 0 0 : ℤ) : ZMod N) = r := by
  change (((r : ℕ) : ℤ) : ZMod N) = _
  rw [Int.cast_natCast]

/-- Before passing to the quotient, dilation after the j-th representative is
the correction matrix applied to (z+j)/r. -/
theorem translated_point (j : ZMod r) (z : ℍ) :
    dilatePoint r (Fact.out : r.Prime).pos ((representative cop (some j)).val • z) =
      correction cop • J0.GoodHecke.divided r (Fact.out : r.Prime).pos j.val z := by
  let t := (J0.GoodHecke.bezout cop).val.1
  let u := (J0.GoodHecke.bezout cop).val.2
  apply UpperHalfPlane.ext
  change (r : ℂ)*(((representative cop (some j)).val • z : ℍ) : ℂ) = _
  rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
  let w := (z : ℂ)
  let k := (j.val : ℂ)
  change (r : ℂ) * (((1 : ℤ) * w + ((t + (j.val : ℤ) : ℤ) : ℂ)) /
    ((N : ℂ)*w + ((1+(N:ℤ)*(t+j.val) : ℤ) : ℂ))) =
    (r*((w+k)/r)+(t:ℂ))/(N*((w+k)/r)+(u:ℂ))
  push_cast
  have nr : (r : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : r.Prime).ne_zero
  have bz : (r : ℂ)*u-N*t = 1 := by exact_mod_cast (J0.GoodHecke.bezout cop).property
  have den : (N : ℂ)*((w+k)/r)+u = (N*w+(1+N*(t+k)))/r := by
    field_simp
    linear_combination bz
  rw [den,div_div_eq_mul_div,mul_div_cancel₀ _ nr]
  dsimp [k]
  ring

end OggCES.J1.GoodHecke

