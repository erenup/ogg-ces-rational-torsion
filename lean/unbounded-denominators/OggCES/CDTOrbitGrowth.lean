module

public import OggCES.CDTBoundedOrbitDoubling
public import OggCES.CDTAnalyticDegree
public import OggCES.CDTSparsePrimeGrowth

/-! Repeated growth of bounded dilation orbits along one fixed progression.
The exact square is only needed at the first prime. -/

@[expose] public section

noncomputable section

namespace OggCES.CDT.WeakFields

open J0 J0.CongruenceFourier J0.TraceCongruence OggCES.CDT.Ihara CongruenceSubgroup
open scoped MatrixGroups

private theorem seed_packet {n : ℕ} (hn : 0 < n) (a : BoundedForm (2*n)) (bad : a.value ∉ M n) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : OrbitPacket (2*n) m, 2 ≤ P.size := by
  let _ := a.finite
  let Q := SL(2,ℤ) ⧸ a.group.normalCore
  let m := Nat.card Q
  have actions : PrincipalPowers (2*n) m a.f := by
    intro x _
    apply a.stabilizer_includes
    apply a.group.normalCore_le
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  let P : OrbitPacket (2*n) m := ⟨Unit, inferInstance, fun _ ↦ a, fun _ ↦ actions⟩
  have eqn : familyStabilizer P.a = (stabilizer a.f).subgroupOf (Gamma (2*n)) := by
    ext g
    exact ⟨fun h ↦ (mem_familyStabilizer _ _).mp h (), fun h ↦ (mem_familyStabilizer _ _).mpr (fun _ ↦ h)⟩
  let _ : (stabilizer a.f).FiniteIndex := Subgroup.finiteIndex_of_le a.stabilizer_includes
  have lo : 0 < (familyStabilizer P.a).index := by rw [eqn]; exact Subgroup.index_pos
  refine ⟨m, Nat.card_pos, P, ?_⟩
  by_contra! h
  have idx : (familyStabilizer P.a).index = 1 := by
    change (familyStabilizer P.a).index < 2 at h
    omega
  have all := Subgroup.index_eq_one.mp idx
  apply a.noncongruence_of_exception hn bad
  refine ⟨2*n, by positivity, fun t ht ↦ ?_⟩
  have fixed : (⟨t,ht⟩ : Gamma (2*n)) ∈ familyStabilizer P.a := all ▸ Subgroup.mem_top _
  have ffix : t ∈ stabilizer a.f := (mem_familyStabilizer _ _).mp fixed ()
  funext z
  simpa only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one] using ffix z

private theorem square_progression {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ j, (p j).Prime ∧ Odd (p j) ∧
      m.Coprime ((p j - 1) / 2) ∧ (2*n)^2 ∣ p j + 1) ∧
      ∃ᶠ j in Filter.atTop, p j ≤ (j+1)^4 := by
  let q := (2*n)^2 * (2*m)
  let _ : NeZero q := ⟨by dsimp [q]; positivity⟩
  obtain ⟨p, mono, spec, small⟩ := progression_frequently_small (show IsUnit (-1 : ZMod q) by simp)
  refine ⟨p, mono, fun j ↦ ?_, small⟩
  have dv : q ∣ p j + 1 := (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; rw [(spec j).2,neg_add_cancel])
  obtain ⟨t, ht⟩ := dv
  have eqn : p j + 1 = 2 * (m * ((2*n)^2 * t)) := by rw [ht]; dsimp [q]; ring
  have pos := (spec j).1.pos
  have d : m ∣ (p j - 1)/2 + 1 := ⟨(2*n)^2*t, by omega⟩
  have cop := (show Nat.Coprime ((p j-1)/2+1) ((p j-1)/2) by simp).coprime_dvd_left d
  refine ⟨(spec j).1, ⟨m * ((2*n)^2 * t) - 1, by omega⟩, cop, ⟨(2*m)*t, ?_⟩⟩
  rw [ht]
  dsimp [q]
  ring

theorem orbit_packet_growth {N m : ℕ} (hn : 0 < N) (hm : 0 < m)
    (P : OrbitPacket (2*N) m) (initial : 2 ≤ P.size) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ j, (p j).Prime) ∧
      (∃ᶠ j in Filter.atTop, p j ≤ (j+1)^4) ∧ ∀ j, ∃ D : OrbitPacket
        (2*radicalLevel N (2*N+1) p j) m, 2^(j+1) ≤ D.size := by
  obtain ⟨p, mono, spec, small⟩ := square_progression hn hm
  let b := 2*N+1
  let L := radicalLevel N b p
  have pos (j : ℕ) : 0 < L j := radicalLevel_pos hn b (fun t ↦ (spec t).1.pos) j
  have prime (j : ℕ) := (spec j).1
  refine ⟨p, mono, prime, small, ?_⟩
  intro j
  change ∃ D : OrbitPacket (2*L j) m, _ ≤ D.size
  induction j with
  | zero =>
    rw [show L 0 = N from radicalLevel_zero ..]
    exact ⟨P, by simpa using initial⟩
  | succ j ih =>
    obtain ⟨D, lo⟩ := ih
    let _ : Fact (p (j+b)).Prime := ⟨prime _⟩
    have fresh := prime_not_dvd_radicalLevel hn mono prime j
    have growth := D.step_growth (Nat.mul_pos (by decide) (pos j)) fresh (spec _).2.1 (spec _).2.2.1
    rw [show 2*L (j+1) = (2*L j)*p (j+b) by rw [show L (j+1) = L j * p (j+b) from radicalLevel_succ .., Nat.mul_assoc]]
    refine ⟨D.step (prime _).pos, ?_⟩
    cases j with
    | zero =>
      have level : (2*L 0)^2 ∣ p (0+b) + 1 := by simpa [L] using (spec b).2.2.2
      rw [growth.2 (even_two_mul _) level]
      exact Nat.pow_le_pow_left lo 2
    | succ j =>
      have four : 4 ≤ D.size := (Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ j+1+1 by omega)).trans lo
      have sq : 4 * D.size ≤ D.size ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ four
      have double : 2 * D.size ≤ (D.step (prime (j+1+b)).pos).size := by have h := sq.trans growth.1; omega
      rw [pow_succ, Nat.mul_comm _ 2]
      exact (Nat.mul_le_mul_left 2 lo).trans double

/-- The analytic orbit-degree upper bound implies the integer coefficient CDT
by unconditionally iterating the finite monodromy growth theorem. -/
theorem integerCDT_of_packet_orbit_bound
    (bound : ∀ {n : ℕ} (_hn : 0<n) {ι : Type} [Finite ι] (a : ι → BoundedForm (2*n)),
      (familyStabilizer a).index ≤ Module.finrank base (R n) / Module.finrank base (M n)) :
    IntegerCDT := by
  apply integerCDT_of_field_equality
  intro N hn
  by_contra mismatch
  obtain ⟨a, exc⟩ := BoundedForm.exists_exceptional hn (Ne.symm mismatch)
  obtain ⟨m, hm, P, initial⟩ := seed_packet hn a exc
  obtain ⟨p, mono, prime, small, packets⟩ := orbit_packet_growth hn hm P initial
  obtain ⟨finite, C, cpos, upper⟩ := weak_relative_degree_bound
  apply sparse_doubling_contradiction hn (2*N+1) mono prime small cpos
  intro j
  let L := radicalLevel N (2*N+1) p j
  have pos : 0 < L := radicalLevel_pos hn _ (fun t ↦ (prime t).pos) j
  obtain ⟨D, lo⟩ := packets j
  let _ := D.finite
  let _ := finite L
  let inc := IntermediateField.inclusion (principal_le_weak L)
  have _ : FiniteDimensional base (M L) := FiniteDimensional.of_injective inc.toLinearMap inc.injective
  have deg : 2^j ≤ Module.finrank base (R L) / Module.finrank base (M L) :=
    ((Nat.pow_le_pow_right (by decide) (Nat.le_succ j)).trans lo).trans (bound pos D.a)
  have mul : 2^j * Module.finrank base (M L) ≤ Module.finrank base (R L) :=
    (Nat.le_div_iff_mul_le (show 0 < Module.finrank base (M L) from Module.finrank_pos)).mp deg
  apply le_of_mul_le_mul_right _ (show 0 < (Module.finrank base (M L) : ℝ) by exact_mod_cast Module.finrank_pos)
  exact (show (2:ℝ)^j * Module.finrank base (M L) ≤ Module.finrank base (R L) by exact_mod_cast mul).trans (upper L pos)

end OggCES.CDT.WeakFields
