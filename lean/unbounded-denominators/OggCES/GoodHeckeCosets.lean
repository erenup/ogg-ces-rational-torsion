module

public import OggCES.GammaZeroDescent
public import OggCES.JStabilizer
public import Mathlib.GroupTheory.Index

/-! Explicit representatives at a prime r coprime to N for the two projections
from Γ₀(rN). In the second projection these give rz and (z+j)/r. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.GoodHecke

open Matrix UpperHalfPlane CongruenceSubgroup Function
open scoped MatrixGroups

variable {N r : ℕ} [Fact r.Prime] (cop : r.Coprime N)

abbrev group (N : ℕ) := Gamma0 N
abbrev higher (N r : ℕ) := (Gamma0 (r*N)).subgroupOf (Gamma0 N)
abbrev cosets (N r : ℕ) := (Gamma0 N) ⧸ (higher N r)

theorem lower_iff {d : ℕ} {g : SL(2,ℤ)} : g ∈ Gamma0 d ↔ (d : ℤ) ∣ g 1 0 :=
  Gamma0_mem.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)

include cop in
private theorem higher_iff (a : group N) : a ∈ higher N r ↔ (a.val 1 0 : ZMod r) = 0 := by
  change a.val ∈ Gamma0 (r*N) ↔ _
  rw [lower_iff,Nat.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun m ↦ (dvd_mul_right ..).trans m, fun m ↦ cop.isCoprime.mul_dvd m (lower_iff.mp a.property)⟩

/-- The Bezout equation supplying one determinant-one matrix for all r translated terms. -/
def bezout : {p : ℤ × ℤ // (r : ℤ)*p.2 - N*p.1 = 1} := by
  have ex : ∃ p : ℤ × ℤ, (r : ℤ)*p.2 - N*p.1 = 1 := by
    obtain ⟨u,t,e⟩ := cop.isCoprime
    exact ⟨(-t,u),by dsimp; linear_combination e⟩
  exact ⟨ex.choose,ex.choose_spec⟩

def matrix (j : ZMod r) : group N :=
  let k := (bezout cop).val.1 + j.val
  let a : SL(2,ℤ) := ⟨!![1,k;N,1+N*k],by rw [Matrix.det_fin_two_of]; ring⟩
  ⟨a,lower_iff.mpr (dvd_refl _)⟩

def representative (s : Option (ZMod r)) : group N :=
  s.elim 1 (matrix cop)

def coset (g : group N) : cosets N r := QuotientGroup.mk g⁻¹

omit [Fact r.Prime] in
private theorem eq_coset_iff (a b : group N) : coset (r := r) a = coset b ↔ a * b⁻¹ ∈ higher N r := by
  rw [coset,coset,QuotientGroup.eq,inv_inv]

include cop in
theorem normN : (N : ZMod r) ≠ 0 := by
  exact fun e ↦ (Fact.out : r.Prime).coprime_iff_not_dvd.mp cop ((ZMod.natCast_eq_zero_iff _ _).mp e)

theorem matrix_eq_coset (a : group N) (j : ZMod r) :
    coset (r := r) a = coset (matrix cop j) ↔ (a.val 1 0 : ZMod r) * j = a.val 1 1 := by
  rw [eq_coset_iff,higher_iff cop]
  let t := (bezout cop).val.1
  have bz : 1 + (N : ZMod r) * t = 0 := by
    have e := congrArg (Int.castRingHom (ZMod r)) (bezout cop).property
    simp at e
    linear_combination -e
  change (((a.val.val * (matrix cop j).val⁻¹.val) 1 0 : ℤ) : ZMod r) = 0 ↔ _
  rw [(Matrix.two_mul_expl _ _).2.2.1,Matrix.SpecialLinearGroup.SL2_inv_expl]
  change ((a.val 1 0 * (1 + N*(t+j.val)) + a.val 1 1 * (-(N:ℤ)) : ℤ) : ZMod r) = 0 ↔ _
  push_cast
  rw [ZMod.natCast_zmod_val]
  have e : 1 + (N : ZMod r)*((t : ZMod r)+j) = N*j := by linear_combination bz
  rw [e,show (a.val 1 0 : ZMod r) * (N*j) + a.val 1 1 * -N = N*(a.val 1 0*j-a.val 1 1) by ring,
    mul_eq_zero,or_iff_right (normN cop),sub_eq_zero]

include cop in
theorem one_eq_coset (a : group N) : coset (r := r) a = coset 1 ↔ (a.val 1 0 : ZMod r) = 0 := by
  rw [eq_coset_iff,inv_one,mul_one,higher_iff cop]

theorem column (j : ZMod r) : (((matrix cop j).val 1 0 : ℤ) : ZMod r) = N := by change ((N : ℤ) : ZMod r) = _; simp

/-- The right cosets, written as left cosets by taking inverses, consist of
the diagonal representative and one translated representative for each residue. -/
def representatives : Option (ZMod r) ≃ cosets N r :=
  Equiv.ofBijective (fun s ↦ coset (representative cop s)) ⟨by
    rintro (_ | i) (_ | j) eq
    · rfl
    · exact False.elim (normN cop ((column cop j) ▸ (one_eq_coset cop _).mp eq.symm))
    · exact False.elim (normN cop ((column cop i) ▸ (one_eq_coset cop _).mp eq))
    · have e1 := (matrix_eq_coset cop (matrix cop i) i).mp rfl
      have e2 := (matrix_eq_coset cop (matrix cop i) j).mp eq
      exact congrArg some (mul_left_cancel₀ (show (((matrix cop i).val 1 0 : ℤ) : ZMod r) ≠ 0 by
        rw [column]; exact normN cop) (e1.trans e2.symm)),by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      let a := g⁻¹
      have e : coset (r := r) a = QuotientGroup.mk g := by simp [a,coset]
      by_cases z : (a.val 1 0 : ZMod r) = 0
      · exact ⟨none,((one_eq_coset cop a).mpr z).symm.trans e⟩
      · let j := (a.val 1 1 : ZMod r) / a.val 1 0
        exact ⟨some j,((matrix_eq_coset cop a j).mpr (by simpa only [j] using mul_div_cancel₀ (a.val 1 1 : ZMod r) z)).symm.trans e⟩⟩

include cop in
theorem relative_index : (Gamma0 (r*N)).relIndex (Gamma0 N) = r+1 := by
  change Nat.card (cosets N r) = _
  rw [← Nat.card_congr (representatives cop),Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]

def divided (r : ℕ) (hr : 0 < r) (j : ℕ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + j) / r, by
    change 0 < (((z : ℂ) + (j : ℝ))/((r : ℝ) : ℂ)).im
    rw [Complex.div_ofReal_im,Complex.add_im]
    simpa using div_pos z.im_pos (show (0 : ℝ) < r by exact_mod_cast hr)⟩

/-- The two shapes in the classical Hecke product come from the two
projections of the representatives just counted. -/
theorem translated_term (j : ZMod r) (z : ℍ) (f : ℍ → ℂ)
    (inv : ∀ g ∈ Gamma0 N, ∀ w : ℍ, f (g • w) = f w) :
    f (dilatePoint r (Fact.out : r.Prime).pos ((matrix cop j).val • z)) =
      f (divided r (Fact.out : r.Prime).pos j.val z) := by
  let t := (bezout cop).val.1
  let u := (bezout cop).val.2
  let a : SL(2,ℤ) := ⟨!![r,t;N,u],by rw [Matrix.det_fin_two_of,mul_comm t]; exact (bezout cop).property⟩
  have ha : a ∈ Gamma0 N := lower_iff.mpr (dvd_refl _)
  rw [← inv a ha (divided r (Fact.out : r.Prime).pos j.val z)]
  apply congrArg f
  apply UpperHalfPlane.ext
  change (r : ℂ)*(((matrix cop j).val • z : ℍ) : ℂ) = _
  rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
  let x := (z : ℂ)
  let k := (j.val : ℂ)
  change (r : ℂ) * (((1 : ℤ) * x + ((t + (j.val : ℤ) : ℤ) : ℂ)) /
    ((N : ℂ)*x + ((1+(N:ℤ)*(t+j.val) : ℤ) : ℂ))) =
    (r*((x+k)/r)+(t:ℂ))/(N*((x+k)/r)+(u:ℂ))
  push_cast
  have nr : (r : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : r.Prime).ne_zero
  have bz : (r : ℂ)*u-N*t = 1 := by exact_mod_cast (bezout cop).property
  have den : (N : ℂ)*((x+k)/r)+u = (N*x+(1+N*(t+k)))/r := by
    field_simp
    linear_combination bz
  rw [den,div_div_eq_mul_div,mul_div_cancel₀ _ nr]
  dsimp [k]
  ring

/-- A representative-indexed product of the actual analytic pullbacks. -/
theorem product_formula (z : ℍ) (f : ℍ → ℂ)
    (inv : ∀ g ∈ Gamma0 N, ∀ w : ℍ, f (g • w) = f w) :
    letI := Fintype.ofEquiv (Option (ZMod r)) (representatives cop)
    ∏ q : cosets N r, f (dilatePoint r (Fact.out : r.Prime).pos
        ((representative cop ((representatives cop).symm q)).val • z)) =
      f (dilatePoint r (Fact.out : r.Prime).pos z) *
        ∏ j : ZMod r, f (divided r (Fact.out : r.Prime).pos j.val z) := by
  classical
  let := Fintype.ofEquiv (Option (ZMod r)) (representatives cop)
  rw [← (representatives cop).prod_comp]
  simp only [Equiv.symm_apply_apply,Fintype.prod_option]
  change f (dilatePoint r _ ((1 : SL(2,ℤ)) • z)) * _ = _
  rw [one_smul]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ translated_term cop j z f inv

end OggCES.J0.GoodHecke
