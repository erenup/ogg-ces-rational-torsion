import OggCES.GammaZeroSignedCuspidalClasses
import OggCES.CyclicThreeSaturation

/-! # The generator and order-three tests for a squarefree-level sign component -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open ModularCurve UpstreamModular

variable (N : ℕ) [NeZero N]

/-- The rational three-primary subgroup in a specified system of signs. -/
def signedThree (e : exactPrimes N → Bool) : AddSubgroup (rationalJZero N) :=
  OggCES.jointSignSubgroup (rationalOperator N) e ⊓ AddCommGroup.primaryComponent (rationalJZero N) 3

theorem three_primary_le_iff_each_sign :
    AddCommGroup.primaryComponent (rationalJZero N) 3 ≤ rationalCuspidalPoints N ↔
      ∀ e : exactPrimes N → Bool, signedThree N e ≤ rationalCuspidalPoints N := by
  classical
  constructor
  · exact fun full _ _ h => full h.2
  intro each
  apply (primary_le_iff_joint_signs N 3 (by decide) _).mpr
  intro x hx signs
  let e (p : exactPrimes N) := decide (rationalOperator N p x = x)
  apply each e
  refine ⟨fun p => ?_, hx⟩
  by_cases fixed : rationalOperator N p x = x
  · simp [e, fixed, OggCES.signHom]
  · simpa only [e, decide_eq_false fixed, OggCES.signHom, Bool.false_eq_true, if_false,
      AddMonoidHom.neg_apply, AddMonoidHom.id_apply] using (signs p).resolve_left fixed

/-- Divisibility of a signed rational three-primary point by three can be
tested in all rational points. A third with the prescribed signs then exists. -/
theorem signed_third_iff (e : exactPrimes N → Bool) (g : rationalJZero N) (hg : g ∈ signedThree N e) :
    (∃ y : rationalJZero N, (3 : ℕ) • y = g) ↔ ∃ y ∈ signedThree N e, (3 : ℕ) • y = g := by
  refine ⟨?_, fun ⟨y, _, eqn⟩ => ⟨y, eqn⟩⟩
  rintro ⟨x, third⟩
  obtain ⟨k, kill⟩ := hg.2
  let f : rationalJZero N →+ rationalJZero N := (3 : ℕ) • AddMonoidHom.id _
  have comm (i : exactPrimes N) (a : rationalJZero N) : f (rationalOperator N i a) = rationalOperator N i (f a) :=
    ((rationalOperator N i).map_nsmul 3 a).symm
  obtain ⟨y, rep, eig⟩ := OggCES.exists_signed_preimage_of_odd (rationalOperator_square N) (rationalOperator_commute N)
    f comm e Finset.univ g ⟨x, third⟩ (show Odd (3^k : ℕ) from (show Odd (3 : ℕ) by decide).pow) kill hg.1
  change (3 : ℕ) • y = g at rep
  exact ⟨y, ⟨fun p => eig p (Finset.mem_univ p), k+1, by rw [pow_succ, mul_smul, rep, kill]⟩, rep⟩

/-- At squarefree level each sign requires control of its order-three points
and a single division test on a generator of its three-primary cuspidal subgroup. -/
theorem squarefree_signed_generator_test (level : Squarefree N) (e : exactPrimes N → Bool) :
    ∃ g ∈ rationalCuspidalPoints N ⊓ signedThree N e,
      (∀ y ∈ rationalCuspidalPoints N ⊓ signedThree N e, ∃ a : ℤ, a • g = y) ∧
      (signedThree N e ≤ rationalCuspidalPoints N ↔
        (∀ x : rationalJZero N, (3 : ℕ) • x = 0 →
          x ∈ OggCES.jointSignSubgroup (rationalOperator N) e → x ∈ rationalCuspidalPoints N) ∧
        (g ≠ 0 → ∀ z : rationalJZero N, (3 : ℕ) • z ≠ g)) := by
  let P := signedThree N e
  let H := rationalCuspidalPoints N ⊓ P
  let : IsAddCyclic H := by
    have transport {B D : AddSubgroup (rationalJZero N)} (eqn : B = D) (cyc : IsAddCyclic B) : IsAddCyclic D := by
      subst D
      exact cyc
    exact transport (inf_assoc _ _ _) (signed_primary_cuspidal_cyclic N level e 3 (by decide))
  obtain ⟨u, spans⟩ := IsAddCyclic.exists_generator (α := H)
  have gen (x : rationalJZero N) (hx : x ∈ H) : ∃ a : ℤ, a • u.val = x := by
    obtain ⟨a, eqn⟩ := AddSubgroup.mem_zmultiples_iff.mp (spans (⟨x, hx⟩ : H))
    exact ⟨a, congrArg H.subtype eqn⟩
  have test := OggCES.three_primary_cyclic_test P H (show H ≤ P from inf_le_right)
    (fun _ hx => hx.2) u.val u.property gen
  refine ⟨u.val, u.property, gen, ?_⟩
  constructor
  · intro full
    obtain ⟨small, primitive⟩ := test.mp (fun x hx => ⟨full hx, hx⟩)
    constructor
    · intro x killed signs
      exact (small x ⟨signs, 1, by simpa only [pow_one] using killed⟩ killed).1
    · intro nz z third
      obtain ⟨y, hy, hy3⟩ := (signed_third_iff N e u.val u.property.2).mp ⟨z, third⟩
      exact primitive nz y hy hy3
  · rintro ⟨small, primitive⟩ x hx
    exact (test.mpr ⟨fun y hy killed => ⟨small y killed hy.1, hy⟩, fun nz y _ => primitive nz y⟩ hx).1

/-- In the all-positive sign component at squarefree level only the rational
points killed by three have to be tested. -/
theorem all_positive_three_iff (level : Squarefree N) :
    signedThree N (fun _ => true) ≤ rationalCuspidalPoints N ↔
      ∀ x : rationalJZero N, (3 : ℕ) • x = 0 → (∀ p, rationalOperator N p x = x) → x = 0 := by
  constructor
  · intro full x killed signs
    apply fixed_cuspidal_odd_eq_zero N level x _ (show Odd (3 : ℕ) by decide) killed signs
    exact full ⟨fun p => by simpa [OggCES.signHom] using signs p, 1, by simpa only [pow_one] using killed⟩
  intro small
  obtain ⟨g, hg, _, test⟩ := squarefree_signed_generator_test N level (fun _ => true)
  apply test.mpr
  have trivial {y : rationalJZero N} (member : y ∈ rationalCuspidalPoints N ⊓ signedThree N (fun _ => true)) : y = 0 := by
    obtain ⟨k, hk⟩ := member.2.2
    exact fixed_cuspidal_odd_eq_zero N level y member.1 (show Odd (3^k : ℕ) from (show Odd (3 : ℕ) by decide).pow)
      hk (fun p => by simpa [OggCES.signHom] using member.2.1 p)
  refine ⟨fun x killed signs => ?_, fun nz => (nz (trivial hg)).elim⟩
  rw [small x killed (fun p => by simpa [OggCES.signHom] using signs p)]
  exact (rationalCuspidalPoints N).zero_mem

end OggCES.J0.AtkinLehnerSigns

