import OggCES.GammaOneYangResiduePatterns
import OggCES.GammaOneHolomorphicUnits
import OggCES.GammaOneUnitPatternInduction

/-! # Yang's rational modular units and the prime-power realization lemma -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J1 ModularCurve UpperHalfPlane CongruenceSubgroup Cuspidal
open scoped Manifold

/-- All geometric zeros and poles of the rational Yang function lie at cusps. -/
theorem rationalFunction_open_unit (N : ℕ) [NeZero N] (odd : Odd N)
    (m : ℕ → ℤ) (h : YangLattice N m) (w : GeometricPlace N) (hw : 0 ≤ w.ord (geometricJ N)) :
    w.ord (rationalFunctionHom (x1FunctionField N) (rationalFunction N odd m h).val) = 0 := by
  have holo : MDiff (product N (NeZero.pos N) m) :=
    UpperHalfPlane.mdifferentiable_iff.mpr (product_differentiableOn N (NeZero.pos N) m)
  exact open_unit_of_nonvanishing_generator _ (generator N odd m h) (towerEmbedding_rationalFunction N odd m h)
    holo.continuous (product_ne_zero N (NeZero.pos N) m) w hw

/-- At prime level (Lemma j1real), all residue functions are realized when ℓ≥5.
For ℓ=2 or 3 the zero-sum condition supplies the required congruence modulo 12. -/
theorem prime_level_unit_realization {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (different : ℓ ≠ p) (c : ℕ → ZMod ℓ)
    (allowed : 5 ≤ ℓ ∨ ∑ g ∈ indices p, c g = 0) :
    ∃ u : (x1FunctionField p)ˣ,
      (∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) →
        w.ord (rationalFunctionHom (x1FunctionField p) u.val)=0) ∧
      ∀ n > 0, Fourier.pattern p ℓ (.ofMul u) n = if p ∣ n then 0 else c (representative p n) := by
  let lift (g : ℕ) : ℤ := (c g).val
  have div : (ℓ.gcd 12 : ℤ) ∣ total p lift := by
    rcases allowed with big|zero
    · have two := (Nat.coprime_primes Nat.prime_two (Fact.out : ℓ.Prime)).mpr (show 2≠ℓ by omega)
      have three := (Nat.coprime_primes Nat.prime_three (Fact.out : ℓ.Prime)).mpr (show 3≠ℓ by omega)
      have cop : Nat.Coprime 12 ℓ := (two.mul_left two).mul_left three
      rw [cop.symm.gcd_eq_one,Nat.cast_one]
      exact one_dvd _
    · apply dvd_trans (show (ℓ.gcd 12:ℤ) ∣ (ℓ:ℤ) by exact_mod_cast Nat.gcd_dvd_left ℓ 12)
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [total,moment,one_mul,lift,Int.cast_sum,Int.cast_natCast,ZMod.natCast_zmod_val] using zero
  obtain ⟨m,h,match_⟩ := (prime_pattern_iff (Fact.out : p.Prime) large Fact.out different lift).mpr div
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  refine ⟨rationalFunction p odd m h,rationalFunction_open_unit p odd m h,fun n pos ↦ ?_⟩
  rw [rationalFunction_pattern_at _ _ _ _ _ pos]
  split_ifs with hp
  · rfl
  · have rep := representative_spec odd hp
    have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (match_ _ rep.1)
    simpa only [lift,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero] using eqn

/-- Manuscript Lemma ppreal. Prescribe the mod-ℓ Euler pattern at all indices
prime to p using a rational modular unit on the actual curve X₁(p^a). -/
theorem prime_power_unit_realization {p ℓ a : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (different : ℓ ≠ p) (ha : 2 ≤ a) (c : ℕ → ZMod ℓ) :
    ∃ u : (x1FunctionField (p^a))ˣ,
      (∀ w : GeometricPlace (p^a), 0 ≤ w.ord (geometricJ (p^a)) →
        w.ord (rationalFunctionHom (x1FunctionField (p^a)) u.val) = 0) ∧
      ∀ n > 0, ¬ p ∣ n → Fourier.pattern (p^a) ℓ (.ofMul u) n = c (representative (p^a) n) := by
  obtain ⟨m,h,realizes⟩ := prime_power_realization large different ha c
  let odd : Odd (p^a) := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  exact ⟨rationalFunction (p^a) odd m h,rationalFunction_open_unit (p^a) odd m h,realizes⟩

/-- The residue-class conclusion of the Hecke lemma suffices for matching at
a higher prime-power level. The realizing unit and its divisor are supplied by ppreal. -/
theorem matching_of_residue_patterns {p ℓ a : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (different : ℓ ≠ p) (ha : 2 ≤ a)
    (periodic : ∀ f : (x1FunctionField (p^a))ˣ,
      (∀ w : GeometricPlace (p^a), 0 ≤ w.ord (geometricJ (p^a)) →
        (ℓ:ℤ) ∣ w.ord (rationalFunctionHom (x1FunctionField (p^a)) f.val)) →
      ∃ c : ℕ → ZMod ℓ, ∀ n > 0, ¬ p ∣ n →
        Fourier.pattern (p^a) ℓ (.ofMul f) n = c (representative (p^a) n)) :
    UnitMatchingAway (p^a) p ℓ := by
  intro f hf
  obtain ⟨c,hc⟩ := periodic f hf
  obtain ⟨u,openUnit,vals⟩ := prime_power_unit_realization large different ha c
  exact ⟨u,openUnit,fun n pos off ↦ (hc n pos off).trans (vals n pos off).symm⟩

end OggCES.J1.Yang
