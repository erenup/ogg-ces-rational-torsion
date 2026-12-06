import OggCES.GammaZeroAtkinLehnerCusps
import Theorems.Thm_ModularCurve_ord_cuspInftyBar_coeffEmb_qExpand

/-! # At squarefree level the Atkin–Lehner orbit of infinity is the full cusp set -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve
open P2MW.S_ModularCurve_card_poles_jqModC_modularFunctionFieldFullC_eq_cuspCount.CuspCountModC

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "j" => CharPModel.jBar N

def cuspActionGroup : Subgroup (SemilinearAut C E) := Subgroup.closure (Set.range (pointAction N))

private theorem coordinate_reachable (d : ℕ) (dn : d ∣ N) (exact : ∀ p, p.Prime → p ∣ d → p ∈ exactPrimes N) :
    ∃ g ∈ cuspActionGroup N, g • j = geometricCoordinate N dn := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d = 1
    · subst d
      exact ⟨1, (cuspActionGroup N).one_mem, (one_smul _ _).trans (geometricCoordinate_one N).symm⟩
    let p := d.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have pd : p ∣ d := Nat.minFac_dvd d
    let t : exactPrimes N := ⟨p, exact p prime pd⟩
    have kd : d/p ∣ d := Nat.div_dvd_of_dvd pd
    have lower : d/p ∣ N/p := Nat.dvd_of_mul_dvd_mul_right prime.pos (by
      simpa only [Nat.div_mul_cancel pd, Nat.div_mul_cancel (pd.trans dn)] using dn)
    have free : ¬p ∣ d/p := fun h => (exactPrime_spec t).2.2 (h.trans lower)
    have pos : 0 < d := Nat.pos_of_dvd_of_pos dn (NeZero.pos N)
    obtain ⟨g, mem, gj⟩ := ih (d/p) (Nat.div_lt_self pos prime.one_lt) (kd.trans dn)
      (fun q hq div => exact q hq (div.trans kd))
    refine ⟨pointAction N t * g, (cuspActionGroup N).mul_mem (Subgroup.subset_closure ⟨t, rfl⟩) mem, ?_⟩
    rw [mul_smul, gj, pointAction_coordinate]
    apply geometricCoordinate_congr
    change toggle p (d/p) = d
    rw [toggle, if_neg free, Nat.div_mul_cancel pd]

private theorem exact_of_squarefree (level : Squarefree N) {p : ℕ} (prime : p.Prime) (div : p ∣ N) :
    p ∈ exactPrimes N := by
  have cop := Nat.coprime_of_squarefree_mul (show Squarefree (p*(N/p)) from (Nat.mul_div_cancel' div).symm ▸ level)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, div, NeZero.ne N⟩, prime.coprime_iff_not_dvd.mp cop⟩

private def classified {k F : Type*} [Field k] [Field F] [Algebra k F] (a : F) : Prop :=
  ∀ v : Place k F, v.ord a < 0 →
    ∃ d : ℕ, d ∣ N ∧ ∀ w : Place k F, w.ord a = -(d : ℤ) ↔ w = v

omit [NeZero N] in
private theorem classified_of_field_eq {k F : Type*} [Field k] [Field F] [Algebra k F]
    {A B : IntermediateField k F} (eqn : A = B) (a : A)
    (h : classified N (k := k) (IntermediateField.equivOfEq eqn a)) : classified N (k := k) a := by
  subst B
  exact h

private theorem classified_arithmetic (level : Squarefree N) : classified N (k := C) j := by
  let eqn := laurentBaseChange_modularFunctionFieldFull_eq_modularFunctionFieldFullC C N
  apply classified_of_field_eq N eqn
  rw [show IntermediateField.equivOfEq eqn j = ⟨jqModC C, jqModC_mem_full C N⟩ from Subtype.ext (Cuspidal.jBar_series N)]
  intro v neg
  let : NeZero (N : C) := ⟨by exact_mod_cast NeZero.ne N⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C N
  let ζ := (hz.isUnit (NeZero.ne N)).unit
  have prim : IsPrimitiveRoot (ζ : C) N := by simpa only [ζ, IsUnit.unit_spec] using hz
  obtain ⟨a, b, da, _, _, ι, γ, pos, hj, hN, hv⟩ := exists_slotAt_of_ord_neg C N ζ prim neg
  have gcd : Nat.gcd a (N/a) = 1 :=
    Nat.coprime_of_squarefree_mul (show Squarefree (a*(N/a)) from (Nat.mul_div_cancel' da).symm ▸ level)
  have order : v.ord (jF C N) = -((N/a : ℕ) : ℤ) := by
    simpa only [gcd, Nat.div_one] using (slotWidth C N ζ a b da ι hj hN v γ pos hv).2.1
  have dv := Nat.div_dvd_of_dvd da
  obtain ⟨_, _, unique⟩ := Cuspidal.existsUnique_pole_of_squarefree C N (NeZero.ne (N : C)) level dv
  exact ⟨N/a, dv, fun w => ⟨fun ord => (unique w ord).trans (unique v order).symm, fun eqv => eqv ▸ order⟩⟩

/-- Every geometric cusp at squarefree level is a product of partial
Atkin–Lehner involutions applied to the cusp at infinity. -/
theorem cusp_in_orbit_of_infty (level : Squarefree N) (v : Place C E) (pole : v.ord j < 0) :
    ∃ g ∈ cuspActionGroup N, g • cuspInftyBar N = v := by
  obtain ⟨d, dn, unique⟩ := classified_arithmetic N level v pole
  obtain ⟨g, hg, eqn⟩ := coordinate_reachable N d dn (fun p hp pd => exact_of_squarefree N level hp (pd.trans dn))
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos dn (NeZero.pos N)).ne'⟩
  refine ⟨g⁻¹, (cuspActionGroup N).inv_mem hg, (unique _).mp ?_⟩
  have ord := SemilinearAut.ord_smul g⁻¹ (cuspInftyBar N) (g • j)
  rw [inv_smul_smul, eqn] at ord
  exact ord.trans (ord_cuspInftyBar_coeffEmb_qExpand N d dn)

end OggCES.J0.AtkinLehnerSigns

