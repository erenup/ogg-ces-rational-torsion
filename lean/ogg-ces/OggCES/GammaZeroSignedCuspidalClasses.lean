import OggCES.GammaZeroSquarefreeAtkinOrbit
import OggCES.OddSignedRepresentatives
import Theorems.Thm_ModularCurve_deg_eq_one_modularFunctionFieldBar

/-! # Signed cuspidal divisor classes of odd order at squarefree levels -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve UpstreamModular

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "F₀" => modularFunctionFieldFull N
local notation "A" => Cuspidal.rationalDivisors N
local notation "j" => CharPModel.jBar N

def divisorOperator (p : exactPrimes N) : A →+ A where
  toFun D := ⟨SemilinearAut.degZeroSMulHom (pointAction N p) D.val, divisor_preserves_rational N p D.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' D B := Subtype.ext (map_add _ D.val B.val)

private theorem divisor_square (p : exactPrimes N) (D : A) : divisorOperator N p (divisorOperator N p D) = D := by
  apply Subtype.ext
  apply Subtype.ext
  change pointAction N p • pointAction N p • D.val.val = D.val.val
  rw [← mul_smul, pointAction_square, one_smul]

private theorem divisor_commute (p q : exactPrimes N) (D : A) :
    divisorOperator N p (divisorOperator N q D) = divisorOperator N q (divisorOperator N p D) := by
  apply Subtype.ext
  apply Subtype.ext
  change pointAction N p • pointAction N q • D.val.val = pointAction N q • pointAction N p • D.val.val
  rw [← mul_smul, (pointAction_commute N p q).eq, mul_smul]

/-- The divisor class map on Galois-invariant degree-zero cuspidal divisors. -/
def rationalDivisorClass : A →+ rationalJZero N where
  toFun D := ⟨Pic0.mk D.val, fun σ => by
    change arithmeticGalois F₀ σ • Pic0.mk D.val = Pic0.mk D.val
    rw [SemilinearAut.pic0_smul_mk]
    exact congrArg Pic0.mk (Subtype.ext (D.property.2 σ))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rationalDivisorClass_range : (rationalDivisorClass N).range = rationalCuspidalPoints N := by
  ext x
  rw [mem_rationalCuspidalPoints_iff_invariant_representative]
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D.val, D.property, rfl⟩
  · rintro ⟨D, hD, rep⟩
    exact ⟨⟨D, hD⟩, Subtype.ext rep⟩

private theorem class_intertwines (p : exactPrimes N) (D : A) :
    rationalDivisorClass N (divisorOperator N p D) = rationalOperator N p (rationalDivisorClass N D) :=
  Subtype.ext (SemilinearAut.pic0_smul_mk (pointAction N p) D.val).symm

/-- At every level a cuspidal class of odd order with prescribed signs has
a rational cuspidal divisor representative with those same signs. -/
theorem signed_representative (e : exactPrimes N → Bool) (x : rationalJZero N)
    (cusp : x ∈ rationalCuspidalPoints N) {m : ℕ} (odd : Odd m) (kill : m • x = 0)
    (signs : x ∈ OggCES.jointSignSubgroup (rationalOperator N) e) :
    ∃ D : OggCES.jointSignSubgroup (divisorOperator N) e, rationalDivisorClass N D.val = x := by
  rw [← rationalDivisorClass_range] at cusp
  obtain ⟨D, rep, eig⟩ := OggCES.exists_signed_preimage_of_odd (divisor_square N) (divisor_commute N)
    (rationalDivisorClass N) (class_intertwines N) e Finset.univ x cusp odd kill signs
  exact ⟨⟨D, fun p => eig p (Finset.mem_univ p)⟩, rep⟩

omit [NeZero N] in
private theorem invariant_on_orbit {T : Type*} (f : Place C E → T)
    (gens : ∀ p : exactPrimes N, ∀ v, f (pointAction N p • v) = f v)
    {g} (hg : g ∈ cuspActionGroup N) : ∀ v, f (g • v) = f v := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => obtain ⟨p, rfl⟩ := hg; exact gens p
  | one => intro v; rw [one_smul]
  | mul g h _ _ ih jh => intro v; rw [mul_smul, ih, jh]
  | inv g _ ih => intro v; simpa only [smul_inv_smul] using (ih (g⁻¹ • v)).symm

private theorem signed_abs (e : exactPrimes N → Bool) (D : OggCES.jointSignSubgroup (divisorOperator N) e)
    (p : exactPrimes N) (v : Place C E) :
    (D.val.val.val (pointAction N p • v)).natAbs = (D.val.val.val v).natAbs := by
  let V := D.val.val.val
  have action := SemilinearAut.divisor_smul_apply_smul (pointAction N p) V v
  have sign := D.property p
  cases eqn : e p with
  | false =>
    have h : divisorOperator N p D.val = -D.val := by simp [OggCES.signHom, eqn] at sign; exact sign
    have neg : pointAction N p • V = -V := congrArg (fun a : A => a.val.val) h
    rw [neg] at action
    change -(V (pointAction N p • v)) = V v at action
    exact (Int.natAbs_neg _).symm.trans (congrArg Int.natAbs action)
  | true =>
    have h : divisorOperator N p D.val = D.val := by simp [OggCES.signHom, eqn] at sign; exact sign
    have pos : pointAction N p • V = V := congrArg (fun a : A => a.val.val) h
    rw [pos] at action
    exact congrArg Int.natAbs action

/-- Evaluation at infinity embeds each simultaneous sign group of degree-zero
rational cuspidal divisors in ℤ at squarefree level. -/
theorem signed_divisors_cyclic (level : Squarefree N) (e : exactPrimes N → Bool) :
    IsAddCyclic (OggCES.jointSignSubgroup (divisorOperator N) e) := by
  let ev : OggCES.jointSignSubgroup (divisorOperator N) e →+ ℤ :=
    { toFun := fun D => D.val.val.val (cuspInftyBar N), map_zero' := rfl, map_add' := fun _ _ => rfl }
  apply isAddCyclic_of_injective ev
  apply (injective_iff_map_eq_zero ev).mpr
  intro D hz
  change D.val.val.val (cuspInftyBar N) = 0 at hz
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Finsupp.ext
  intro v
  change D.val.val.val v = 0
  by_cases openPlace : 0 ≤ v.ord j
  · exact D.val.property.1 v openPlace
  · obtain ⟨g, mem, move⟩ := cusp_in_orbit_of_infty N level v (lt_of_not_ge openPlace)
    have h := invariant_on_orbit N (fun w => (D.val.val.val w).natAbs) (signed_abs N e D) mem (cuspInftyBar N)
    simpa only [move, hz, Int.natAbs_zero, Int.natAbs_eq_zero] using h

/-- For every odd prime ℓ and every sign system, the ℓ-primary part of the
rational cuspidal subgroup in that sign system is cyclic at squarefree level. -/
theorem signed_primary_cuspidal_cyclic (level : Squarefree N) (e : exactPrimes N → Bool) (ℓ : ℕ) (odd : Odd ℓ) :
    IsAddCyclic (rationalCuspidalPoints N ⊓ OggCES.jointSignSubgroup (rationalOperator N) e ⊓
      AddCommGroup.primaryComponent (rationalJZero N) ℓ : AddSubgroup (rationalJZero N)) := by
  let Aₑ := OggCES.jointSignSubgroup (divisorOperator N) e
  let f := (rationalDivisorClass N).comp Aₑ.subtype
  let : IsAddCyclic Aₑ := signed_divisors_cyclic N level e
  let : IsAddCyclic f.range := isAddCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  apply AddSubgroup.isAddCyclic_of_le (H' := f.range)
  intro x hx
  obtain ⟨⟨cusp, signs⟩, k, kill⟩ := hx
  exact signed_representative N e x cusp (odd.pow (n := k)) kill signs

private theorem all_positive_divisor_zero (level : Squarefree N)
    (D : OggCES.jointSignSubgroup (divisorOperator N) (fun _ => true)) : D = 0 := by
  classical
  let V := D.val.val.val
  have fixed (p : exactPrimes N) (v : Place C E) : V (pointAction N p • v) = V v := by
    have h : divisorOperator N p D.val = D.val := by simpa [OggCES.signHom] using D.property p
    have pos : pointAction N p • V = V := congrArg (fun a : A => a.val.val) h
    have act := SemilinearAut.divisor_smul_apply_smul (pointAction N p) V v
    rwa [pos] at act
  let c := V (cuspInftyBar N)
  have coeff (v : Place C E) (mem : v ∈ V.support) : V v = c := by
    have pole : v.ord j < 0 := lt_of_not_ge (fun reg => Finsupp.mem_support_iff.mp mem (D.val.property.1 v reg))
    obtain ⟨g, hg, move⟩ := cusp_in_orbit_of_infty N level v pole
    exact move ▸ invariant_on_orbit N V fixed hg (cuspInftyBar N)
  have mass : Divisor.degree V = 0 := D.val.val.property
  rw [Divisor.degree, Finsupp.liftAddHom_apply] at mass
  change ∑ v ∈ V.support, V v * (v.deg : ℤ) = 0 at mass
  simp only [deg_eq_one_modularFunctionFieldBar, Nat.cast_one, mul_one] at mass
  have eqn : (∑ v ∈ V.support, V v) = ∑ _v ∈ V.support, c := Finset.sum_congr rfl coeff
  rw [eqn, Finset.sum_const, nsmul_eq_mul] at mass
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Finsupp.ext
  intro v
  change V v = 0
  by_cases mem : v ∈ V.support
  · have nz : (V.support.card : ℤ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨v, mem⟩).ne'
    exact (coeff v mem).trans ((mul_eq_zero.mp mass).resolve_left nz)
  · exact Finsupp.notMem_support_iff.mp mem

/-- An odd-order rational cuspidal class at squarefree level on which all
partial Atkin–Lehner operators act by +1 is zero. -/
theorem fixed_cuspidal_odd_eq_zero (level : Squarefree N) (x : rationalJZero N)
    (cusp : x ∈ rationalCuspidalPoints N) {m : ℕ} (odd : Odd m) (kill : m • x = 0)
    (fixed : ∀ p : exactPrimes N, rationalOperator N p x = x) : x = 0 := by
  obtain ⟨D, rep⟩ := signed_representative N (fun _ => true) x cusp odd kill
    (fun p => by simpa [OggCES.signHom] using fixed p)
  have zero : D.val = 0 := congrArg Subtype.val (all_positive_divisor_zero N level D)
  rw [zero, map_zero] at rep
  exact rep.symm

end OggCES.J0.AtkinLehnerSigns

