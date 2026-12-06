module

public import OggCES.CDTIharaPairCSP
public import OggCES.CDTIharaDiagonalSign
public import OggCES.CDTProgressionGrowth

/-! Joint independence of two monodromy coordinates and the reduction
coordinate in the progression supplied by the diagonal sign. -/

@[expose] public section

namespace OggCES.CDT.WeakFields

open J0 OggCES.CDT.Ihara CongruenceSubgroup
open scoped MatrixGroups

/-- The square-level sign and the arithmetic congruence subgroup theorem
give joint surjectivity whenever the odd half-period is prime to the
order of the abelian monodromy quotient. -/
theorem joint_surjective_of_square_level {n p : ℕ} [Fact p.Prime]
    (even : Even n) (level : n ^ 2 ∣ p + 1)
    {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n) (width : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q) (hf : Function.Surjective f)
    (ker : ∀ h : H, f ⟨h.val, hH h.property⟩ = 1)
    (cop : (Nat.card (Group.Abelianization Q)).Coprime ((p - 1) / 2)) :
    Function.Surjective (jointEdgeMap (p := p) f) := by
  have fresh : ¬ p ∣ n := by
    intro h
    have bad : p ∣ p + 1 := (h.trans (dvd_pow_self n (by decide : 2 ≠ 0))).trans level
    have prime : p.Prime := Fact.out
    exact prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr bad)
  exact jointEdgeMap_surjective_of_sq_dvd_succ even level fresh hH width f ker
    (pair_surjective fresh hH width f hf ker) cop

/-- At a fixed level and for fixed finite monodromy, a single residue class
of primes makes all three coordinates jointly surjective. -/
theorem joint_surjective_of_progression {n p : ℕ} [Fact p.Prime] (even : Even n)
    {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n) (width : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q) (hf : Function.Surjective f)
    (ker : ∀ h : H, f ⟨h.val, hH h.property⟩ = 1)
    (level : n ^ 2 * (2 * Nat.card (Group.Abelianization Q)) ∣ p + 1) :
    Function.Surjective (jointEdgeMap (p := p) f) := by
  apply joint_surjective_of_square_level even ((dvd_mul_right ..).trans level) hH width f hf ker
  let k := Nat.card (Group.Abelianization Q)
  obtain ⟨t, ht⟩ := level
  have eqn : p + 1 = 2 * (k * (n ^ 2 * t)) := by
    change p + 1 = n ^ 2 * (2 * k) * t at ht
    rw [ht]
    ring
  have prime : p.Prime := Fact.out
  have pp := prime.pos
  have dvd : k ∣ (p - 1) / 2 + 1 := ⟨n ^ 2 * t, by omega⟩
  exact (show Nat.Coprime ((p - 1) / 2 + 1) ((p - 1) / 2) by simp [Nat.coprime_self_add_left]).coprime_dvd_left dvd

/-- For fixed level and quotient, the progression gives distinct eligible
primes with the polynomial subsequence bound used by the degree argument. -/
theorem joint_surjective_prime_sequence {n : ℕ} (hn : 0 < n) (even : Even n)
    {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n) (width : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q) (hf : Function.Surjective f)
    (ker : ∀ h : H, f ⟨h.val, hH h.property⟩ = 1) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ j, (p j).Prime ∧
      Function.Surjective (jointEdgeMap (p := p j) f)) ∧
      ∃ᶠ j in Filter.atTop, p j ≤ (j + 1)^4 := by
  let m := n ^ 2 * (2 * Nat.card (Group.Abelianization Q))
  have cardpos : 0 < Nat.card (Group.Abelianization Q) := Nat.card_pos
  let _ : NeZero m := ⟨by dsimp [m]; positivity⟩
  obtain ⟨p, mono, spec, small⟩ := progression_frequently_small (show IsUnit (-1 : ZMod m) by simp)
  refine ⟨p, mono, fun j ↦ ?_, small⟩
  let _ : Fact (p j).Prime := ⟨(spec j).1⟩
  refine ⟨(spec j).1, joint_surjective_of_progression even hH width f hf ker ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ m).mp
  push_cast
  rw [(spec j).2, neg_add_cancel]

end OggCES.CDT.WeakFields
