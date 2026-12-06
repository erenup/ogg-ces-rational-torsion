module

public import OggCES.DivisorCriterion
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Int.GCD

/-!
# Primary torsion and the final deductions

All Jacobian-specific inputs are theorem parameters. The ambient abelian
group need not be finite, or even finitely generated.
-/

@[expose] public section

namespace OggCES

variable {G : Type*} [AddCommGroup G]

private theorem mem_of_coprime_multiples (S : AddSubgroup G) {a b : ℕ}
    (hab : a.Coprime b) {x : G} (ha : a • x ∈ S) (hb : b • x ∈ S) : x ∈ S := by
  let q := QuotientAddGroup.mk' S
  apply (QuotientAddGroup.eq_zero_iff x).1
  apply (nsmul_eq_zero_iff_of_coprime hab).1
  change a • q x = 0 ∧ b • q x = 0
  rw [← map_nsmul, ← map_nsmul]
  exact ⟨(QuotientAddGroup.eq_zero_iff _).2 ha, (QuotientAddGroup.eq_zero_iff _).2 hb⟩

/-- Primary-to-global step used in the proofs of Theorems A and B. -/
theorem torsion_le_of_primary_le (S : AddSubgroup G)
    (h : ∀ p : ℕ, p.Prime → AddCommGroup.primaryComponent G p ≤ S) :
    AddCommGroup.torsion G ≤ S := by
  have aux (n : ℕ) : 0 < n → ∀ x : G, n • x = 0 → x ∈ S := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p k hp =>
      intro _ x hx
      exact h p hp ⟨k, hx⟩
    | coprime a b ha hb hab ia ib =>
      intro _ x hx
      apply mem_of_coprime_multiples S hab
      · exact ib (by omega) _ (by simpa [← mul_smul, Nat.mul_comm b a] using hx)
      · exact ia (by omega) _ (by simpa [← mul_smul] using hx)
  intro x hx
  obtain ⟨n, hn, hnx⟩ := ((AddCommGroup.mem_torsion x).1 hx).exists_nsmul_eq_zero
  exact aux n hn x hnx

/-- For a torsion subgroup, containment of all p-primary points is equivalent
to p-saturation in the whole ambient group. This is the group-theoretic
argument in the converse to the Kummer lemma. -/
theorem saturated_iff_primary_le (S : AddSubgroup G) (hS : S ≤ AddCommGroup.torsion G)
    {p : ℕ} (hp : p.Prime) :
    SaturatedAt S p ↔ AddCommGroup.primaryComponent G p ≤ S := by
  refine ⟨SaturatedAt.primary_le, fun h x hx ↦ ?_⟩
  obtain ⟨b, hb, hbx⟩ := ((AddCommGroup.mem_torsion _).1 (hS hx)).exists_nsmul_eq_zero
  let n := b * p
  have hn : n ≠ 0 := Nat.mul_ne_zero hb.ne' hp.ne_zero
  have hnx : n • x = 0 := by simpa [n, mul_smul] using hbx
  apply mem_of_coprime_multiples S (Nat.coprime_ordCompl hp hn) hx
  apply h
  refine ⟨n.factorization p, ?_⟩
  simpa only [← mul_smul, Nat.ordProj_mul_ordCompl_eq_self] using hnx

variable {F D Y : Type*} [AddCommGroup F] [AddCommGroup D]
  [AddCommGroup Y] [HasUniqueDiv Y]

/-- Both directions of §2's divisor criterion. Surjectivity is supplied
geometrically by the rational cusp, and the torsion inclusion by
Manin–Drinfeld, when applying this to modular curves. -/
theorem factorization_iff_primary_le_cuspidal (principal : F →+ D) (restrict : D →+ Y)
    (surj : Function.Surjective restrict)
    (md : cuspidalClasses principal restrict ≤ AddCommGroup.torsion (D ⧸ principal.range))
    {p : ℕ} (hp : p.Prime) :
    UnitFactorization (restrict.comp principal) p ↔
      AddCommGroup.primaryComponent (D ⧸ principal.range) p ≤ cuspidalClasses principal restrict :=
  (factorization_iff_cuspidal_saturated principal restrict surj hp.ne_zero).trans
    (saturated_iff_primary_le _ md hp)

/-- The B′ conclusion at a single torsion prime from C at that prime.
Intersecting with the ambient primary component expresses each subgroup's
primary part in the same group of divisor classes. -/
theorem primary_eq_of_unitFactorization (principal : F →+ D) (restrict : D →+ Y)
    {p : ℕ} (hp : p.Prime) (fac : UnitFactorization (restrict.comp principal) p) :
    AddCommGroup.torsion (D ⧸ principal.range) ⊓
        AddCommGroup.primaryComponent (D ⧸ principal.range) p =
      cuspidalClasses principal restrict ⊓
        AddCommGroup.primaryComponent (D ⧸ principal.range) p := by
  have ht : AddCommGroup.primaryComponent (D ⧸ principal.range) p ≤
      AddCommGroup.torsion (D ⧸ principal.range) := by
    rintro x ⟨k, hk⟩
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨p ^ k, pow_pos hp.pos k, hk⟩
  rw [inf_eq_right.mpr ht, inf_eq_right.mpr
    (primary_le_cuspidal_of_factorization principal restrict hp.ne_zero fac)]

/-- Algebraic last step of A. The factorization inputs cover 2, the indicated
3-branch, and primes ≥ 5. The complementary 3-branch is the primary
containment supplied in the paper by Yoo. -/
theorem j0_of_local_inputs (N : ℕ) (principal : F →+ D) (restrict : D →+ Y)
    (rationalCuspPoints : AddSubgroup (D ⧸ principal.range))
    (hdiv : cuspidalClasses principal restrict ≤ rationalCuspPoints)
    (md : rationalCuspPoints ≤ AddCommGroup.torsion (D ⧸ principal.range))
    (atTwo : UnitFactorization (restrict.comp principal) 2)
    (atLarge : ∀ p : ℕ, p.Prime → 5 ≤ p → UnitFactorization (restrict.comp principal) p)
    (atThree : (9 ∣ N ∨ ∀ q : ℕ, q.Prime → q ∣ N → q ≠ 3 → q % 3 = 1) →
      UnitFactorization (restrict.comp principal) 3)
    (yoo : ¬ (9 ∣ N ∨ ∀ q : ℕ, q.Prime → q ∣ N → q ≠ 3 → q % 3 = 1) →
      AddCommGroup.primaryComponent (D ⧸ principal.range) 3 ≤ cuspidalClasses principal restrict) :
    AddCommGroup.torsion (D ⧸ principal.range) = rationalCuspPoints ∧
      rationalCuspPoints = cuspidalClasses principal restrict := by
  have allPrimary : AddCommGroup.torsion (D ⧸ principal.range) ≤
      cuspidalClasses principal restrict := by
    apply torsion_le_of_primary_le
    intro p hp
    by_cases h2 : p = 2
    · subst p
      exact primary_le_cuspidal_of_factorization _ _ hp.ne_zero atTwo
    by_cases h3 : p = 3
    · subst p
      by_cases branch : 9 ∣ N ∨ ∀ q : ℕ, q.Prime → q ∣ N → q ≠ 3 → q % 3 = 1
      · exact primary_le_cuspidal_of_factorization _ _ hp.ne_zero (atThree branch)
      · exact yoo branch
    have h4 : p ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have hp2 := hp.two_le
    exact primary_le_cuspidal_of_factorization _ _ hp.ne_zero (atLarge p hp (by omega))
  exact ⟨le_antisymm (allPrimary.trans hdiv) md, le_antisymm (md.trans allPrimary) hdiv⟩

/-- At prime level the nonrational cusps form one orbit. Within the cuspidal
divisors its common coefficient is `orbit`; setting it to zero selects
the divisors supported on the rational cusps. -/
def rationalCuspClasses (principal : F →+ D) (restrict : D →+ Y) (orbit : D →+ ℤ) :
    AddSubgroup (D ⧸ principal.range) :=
  (restrict.ker ⊓ orbit.ker).map (QuotientAddGroup.mk' principal.range)

omit [HasUniqueDiv Y] in
/-- The divisor manipulation in the prime-level comparison lemma. The paper's
unit `u_* = E₁^16 E₂^(-4)` has order one at each cusp of the nonrational orbit. -/
theorem cuspComparison_of_order_one (principal : F →+ D) (restrict : D →+ Y)
    (orbit : D →+ ℤ) (u : F) (hu : restrict (principal u) = 0) (ho : orbit (principal u) = 1) :
    cuspidalClasses principal restrict = rationalCuspClasses principal restrict orbit := by
  apply le_antisymm
  · rintro x ⟨d, hd, rfl⟩
    change restrict d = 0 at hd
    refine ⟨d - orbit d • principal u, ⟨?_, ?_⟩, ?_⟩
    · change restrict (d - orbit d • principal u) = 0
      simp [hd, hu]
    · change orbit (d - orbit d • principal u) = 0
      simp [ho]
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      exact ⟨-(orbit d • u), by simp⟩
  · exact AddSubgroup.map_mono inf_le_left

/-- Algebraic last step of B. Prime-to-level factorization gives those primary
parts in the stable cuspidal divisor group. An order-one modular unit
identifies this group with classes supported on the rational cusps. -/
theorem j1_of_local_inputs (p : ℕ) (principal : F →+ D) (restrict : D →+ Y)
    (orbit : D →+ ℤ) (u : F) (hu : restrict (principal u) = 0) (ho : orbit (principal u) = 1)
    (md : rationalCuspClasses principal restrict orbit ≤ AddCommGroup.torsion (D ⧸ principal.range))
    (away : ∀ q : ℕ, q.Prime → q ≠ p → UnitFactorization (restrict.comp principal) q)
    (ohta : AddCommGroup.primaryComponent (D ⧸ principal.range) p ≤
      rationalCuspClasses principal restrict orbit) :
    AddCommGroup.torsion (D ⧸ principal.range) = rationalCuspClasses principal restrict orbit := by
  apply le_antisymm _ md
  apply torsion_le_of_primary_le
  intro q hq
  by_cases h : q = p
  · simpa [h] using ohta
  · rw [← cuspComparison_of_order_one principal restrict orbit u hu ho]
    exact primary_le_cuspidal_of_factorization _ _ hq.ne_zero (away q hq h)

end OggCES
