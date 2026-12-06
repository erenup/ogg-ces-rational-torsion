import Theorems.Thm_ModularCurve_card_poles_jqModC_modularFunctionFieldFullC_eq_cuspCount
import Mathlib.Data.Nat.Squarefree

/-! # The order of j labels the cusps at a squarefree level -/

noncomputable section
namespace ModularCurve.Cuspidal
open AlgebraicCurve
open P2MW.S_ModularCurve_card_poles_jqModC_modularFunctionFieldFullC_eq_cuspCount.CuspCountModC

private theorem gcd_complement {N a : ℕ} (level : Squarefree N) (div : a ∣ N) :
    Nat.gcd a (N/a) = 1 :=
  Nat.coprime_of_squarefree_mul (show Squarefree (a*(N/a)) from (Nat.mul_div_cancel' div).symm ▸ level)

/-- At squarefree level the slot with denominator a has width N/a. -/
private theorem squarefree_slot_order (K : Type*) [Field K] [IsAlgClosed K] (N : ℕ)
    [NeZero N] [NeZero (N : K)] (level : Squarefree N) (ζ : Kˣ) {a b : ℕ} (div : a ∣ N)
    {w : Place K (modularFunctionFieldFullC K N)} (slot : SlotAt K N ζ a b w) :
    w.ord (jF K N) = -((N/a : ℕ) : ℤ) := by
  obtain ⟨_, ι, γ, positive, hj, hN, hι⟩ := slot
  have order := (slotWidth K N ζ a b div ι hj hN w γ positive hι).2.1
  simpa only [gcd_complement level div, Nat.div_one] using order

/-- On every good geometric fibre of squarefree level, j has exactly one pole
of order d for each positive divisor d of the level. -/
theorem existsUnique_pole_of_squarefree (K : Type*) [Field K] [IsAlgClosed K] (N : ℕ)
    [NeZero N] (good : (N : K) ≠ 0) (level : Squarefree N) {d : ℕ} (div : d ∣ N) :
    ∃! w : Place K (modularFunctionFieldFullC K N),
      w.ord ⟨jqModC K, jqModC_mem_full K N⟩ = -(d : ℤ) := by
  let : NeZero (N : K) := ⟨good⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K N
  let ζ := (hz.isUnit (NeZero.ne N)).unit
  have primitive : IsPrimitiveRoot (ζ : K) N := by simpa only [ζ, IsUnit.unit_spec] using hz
  have dc := Nat.div_dvd_of_dvd div
  have gcd := gcd_complement level dc
  obtain ⟨v, slot⟩ := exists_slotAt K N ζ primitive dc
    (show 0 < Nat.gcd (N/d) (N/(N/d)) by rw [gcd]; decide)
    (show Nat.Coprime (Nat.gcd (N/d) (N/(N/d))) 0 by rw [gcd]; decide)
  refine ⟨v, ?_, ?_⟩
  · exact (squarefree_slot_order K N level ζ dc slot).trans (by rw [Nat.div_div_self div (NeZero.ne N)])
  intro w hw
  have positive := Nat.pos_of_dvd_of_pos div (NeZero.pos N)
  change w.ord (jF K N) = -(d : ℤ) at hw
  have neg : w.ord (jF K N) < 0 := hw.trans_lt (neg_neg_of_pos (by exact_mod_cast positive))
  obtain ⟨a, b, da, _, other⟩ := exists_slotAt_of_ord_neg K N ζ primitive neg
  have order := squarefree_slot_order K N level ζ da other
  have quot : N/a = d := by exact_mod_cast neg_injective (order.symm.trans hw)
  have eqn : a = N/d := by rw [← quot, Nat.div_div_self da (NeZero.ne N)]
  subst a
  apply (slotAt_eq_iff K N ζ primitive dc dc other slot).mpr
  exact ⟨rfl, by rw [gcd]; exact Nat.modEq_one⟩

/-- Two geometric cusps with the same j-order coincide at squarefree level. -/
theorem pole_eq_of_order_eq_squarefree (K : Type*) [Field K] [IsAlgClosed K] (N : ℕ)
    [NeZero N] (good : (N : K) ≠ 0) (level : Squarefree N)
    (v w : Place K (modularFunctionFieldFullC K N))
    (neg : v.ord ⟨jqModC K, jqModC_mem_full K N⟩ < 0)
    (eqn : v.ord ⟨jqModC K, jqModC_mem_full K N⟩ = w.ord ⟨jqModC K, jqModC_mem_full K N⟩) : v = w := by
  let : NeZero (N : K) := ⟨good⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K N
  let ζ := (hz.isUnit (NeZero.ne N)).unit
  have primitive : IsPrimitiveRoot (ζ : K) N := by simpa only [ζ, IsUnit.unit_spec] using hz
  obtain ⟨a, _, div, _, slot⟩ := exists_slotAt_of_ord_neg K N ζ primitive neg
  have order := squarefree_slot_order K N level ζ div slot
  obtain ⟨_, _, unique⟩ := existsUnique_pole_of_squarefree K N good level (Nat.div_dvd_of_dvd div)
  exact (unique v order).trans (unique w (eqn.symm.trans order)).symm

end ModularCurve.Cuspidal
