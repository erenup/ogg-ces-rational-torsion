module

public import OggCES.J0
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.NumberTheory.Padics.RingHoms

/-! # Patterns of rational modular units

Lemma E(b) uses the compact divisor of a rational modular unit to obtain a
positive power that is an eta quotient up to a constant. Its Euler exponents
can then be compared in the torsion-free group of ℓ-adic integers. The power
can be divisible by ℓ.
-/

@[expose] public section

namespace OggCES.J0

theorem etaExponent_gcd (L : ℕ) (hL : 0 < L) (a : ℕ → ℤ) (n : ℕ) :
    etaExponent L a n = etaExponent L a (n.gcd L) := by
  simp only [etaExponent, commonDivisors L _ hL, Nat.gcd_eq_left (Nat.gcd_dvd_right n L)]

/-- The divisor sums determine all entries of an exponent vector on the level divisors. -/
theorem eq_zero_on_divisors_of_etaExponent_eq_zero (L : ℕ) (hL : 0 < L) (a : ℕ → ℤ)
    (ha : ∀ n > 0, etaExponent L a n = 0) : ∀ d ∈ L.divisors, a d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have hsum := ha d hdpos
    rw [etaExponent, commonDivisors L d hL, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)] at hsum
    have hz : ∑ i ∈ d.divisors.erase d, a i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨hne, himem⟩ := Finset.mem_erase.mp hi
      have hid := Nat.dvd_of_mem_divisors himem
      exact ih i (lt_of_le_of_ne (Nat.le_of_dvd hdpos hid) hne)
        (Nat.mem_divisors.mpr ⟨hid.trans (Nat.dvd_of_mem_divisors hd), hL.ne'⟩)
    rw [← Finset.sum_erase_add _ a (Nat.mem_divisors.mpr ⟨dvd_rfl, hdpos.ne'⟩), hz, zero_add]
      at hsum
    exact hsum

/-- A comparison in characteristic zero suffices for both assertions of Lemma E(b). -/
theorem eulerPattern_of_eta_power {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m) (a : ℕ → ℤ) (weight : ∑ d ∈ L.divisors, a d = 0)
    (e : ℕ → R) (coeff : ∀ n > 0, (m : R) * e n = (etaExponent L a n : R)) :
    (∀ n > 0, e n = e (n.gcd L)) ∧ (∀ n > 0, L ∣ n → e n = 0) := by
  have hmR : (m : R) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  constructor
  · intro n hn
    apply mul_left_cancel₀ hmR
    rw [coeff n hn, coeff _ (Nat.gcd_pos_of_pos_right n hL), ← etaExponent_gcd L hL a n]
  · intro n hn hd
    apply mul_left_cancel₀ hmR
    rw [coeff n hn, mul_zero, etaExponent, commonDivisors L n hL, Nat.gcd_eq_right hd, weight,
      Int.cast_zero]

/-- Comparing the normalized exponents of a power identity in the group of functions
gives both conclusions even when the residue characteristic divides the power. -/
theorem eulerPattern_of_function_power {U R : Type*} [AddCommGroup U] [CommRing R]
    [IsDomain R] [CharZero R] {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    (a : ℕ → ℤ) (weight : ∑ d ∈ L.divisors, a d = 0)
    (raw : U →+ (ℕ → R)) {u c eta : U} (power : m • u = c + eta)
    (constant : ∀ n > 0, raw c n = 0)
    (etaCoeff : ∀ n > 0, raw eta n = (etaExponent L a n : R)) :
    (∀ n > 0, raw u n = raw u (n.gcd L)) ∧ (∀ n > 0, L ∣ n → raw u n = 0) := by
  apply eulerPattern_of_eta_power hL hm a weight
  intro n hn
  have h := congrArg (fun x => raw x n) power
  simpa [map_nsmul, Pi.smul_apply, nsmul_eq_mul, constant n hn, etaCoeff n hn] using h

/-- Equal ranks and injectivity give a power identity in the group of units.
Here `cusp` is the divisor on the compact curve, and its kernel consists of constants
in the intended application. Additive notation represents multiplication of functions. -/
theorem exists_eta_power_of_equal_rank {U E D : Type*}
    [AddCommGroup U] [AddCommGroup E] [AddCommGroup D] [Module.Free ℤ D] [Module.Finite ℤ D]
    (cusp : U →+ D) (eta : E →+ U) (inj : Function.Injective (cusp.comp eta))
    (rank : Module.finrank ℤ E = Module.finrank ℤ D) (u : U) :
    ∃ m : ℕ, 0 < m ∧ ∃ e : E, ∃ c : U, cusp c = 0 ∧ m • u = c + eta e := by
  let f := (cusp.comp eta).toIntLinearMap
  have hf : Function.Injective f := inj
  have hfull := (LinearEquiv.ofInjective f hf).finrank_eq.symm.trans rank
  let := f.range.finiteQuotientOfFreeOfRankEq hfull
  let m := Nat.card (D ⧸ f.range)
  have hq : f.range.mkQ (m • cusp u) = 0 := by
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  obtain ⟨e, he⟩ := (Submodule.Quotient.mk_eq_zero f.range).mp hq
  change cusp (eta e) = m • cusp u at he
  exact ⟨m, Nat.card_pos, e, m • u - eta e, by simp [he], by simp⟩

/-- Coefficients before reduction supply the pattern field of `LargePrime.LevelInputs`.
The hypotheses describe the normalized Euler exponent map, the compact divisor, and
the eta product with exponent vector `a e`. The vector coordinates on the level divisors
must distinguish zero in the eta lattice. -/
theorem unitShape_of_eta_lattice {ℓ L : ℕ} [Fact ℓ.Prime] (hL : 0 < L)
    {F Y E D : Type*} [AddCommGroup F] [AddCommGroup Y] [AddCommGroup E] [AddCommGroup D]
    [Module.Free ℤ D] [Module.Finite ℤ D]
    (openDiv : F →+ Y) (cusp : openDiv.ker →+ D) (eta : E →+ openDiv.ker)
    (a : E → ℕ → ℤ) (faithful : ∀ e, (∀ d ∈ L.divisors, a e d = 0) → e = 0)
    (weight : ∀ e, ∑ d ∈ L.divisors, a e d = 0) (rank : Module.finrank ℤ E = Module.finrank ℤ D)
    (raw : openDiv.ker →+ (ℕ → ℤ_[ℓ])) (pat : F →+ (ℕ → ZMod ℓ))
    (constant : ∀ c, cusp c = 0 → ∀ n > 0, raw c n = 0)
    (etaCoeff : ∀ e n, 0 < n → raw (eta e) n = (etaExponent L (a e) n : ℤ_[ℓ]))
    (reduce : ∀ u : openDiv.ker, ∀ n > 0, pat u n = PadicInt.toZMod (raw u n))
    (u : F) (hu : openDiv u = 0) :
    (∀ n > 0, pat u n = pat u (n.gcd L)) ∧ (∀ n > 0, L ∣ n → pat u n = 0) := by
  have inj : Function.Injective (cusp.comp eta) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro e he
    apply faithful
    apply eq_zero_on_divisors_of_etaExponent_eq_zero L hL
    intro n hn
    exact_mod_cast (etaCoeff e n hn).symm.trans (constant (eta e) he n hn)
  let v : openDiv.ker := ⟨u, hu⟩
  obtain ⟨m, hm, e, c, hc, hv⟩ := exists_eta_power_of_equal_rank cusp eta inj rank v
  obtain ⟨shape, vanishes⟩ := eulerPattern_of_function_power hL hm (a e) (weight e) raw hv
    (constant c hc) (etaCoeff e)
  change (∀ n > 0, pat v n = pat v (n.gcd L)) ∧ (∀ n > 0, L ∣ n → pat v n = 0)
  constructor
  · intro n hn
    rw [reduce v n hn, reduce v _ (Nat.gcd_pos_of_pos_right n hL), shape n hn]
  · intro n hn hd
    rw [reduce v n hn, vanishes n hn hd, map_zero]

/-- Comparison of the compact-divisor and eta lattices at level L, together with
the normalization of ℓ-adic Euler exponents. Both lattices admit models in small types
(for instance finite tuples of integers). -/
structure UnitLatticeComparison (ℓ L : ℕ) [Fact ℓ.Prime] {F Y : Type*}
    [AddCommGroup F] [AddCommGroup Y] (openDiv : F →+ Y) (pat : F →+ (ℕ → ZMod ℓ)) where
  /-- Lattice of rational cuspidal divisors of degree zero. -/
  Divisors : Type
  /-- Lattice of weight-zero eta exponent vectors. -/
  Exponents : Type
  [divisorGroup : AddCommGroup Divisors]
  [exponentGroup : AddCommGroup Exponents]
  [divisorFree : Module.Free ℤ Divisors]
  [divisorFinite : Module.Finite ℤ Divisors]
  cusp : openDiv.ker →+ Divisors
  eta : Exponents →+ openDiv.ker
  a : Exponents → ℕ → ℤ
  faithful : ∀ e, (∀ d ∈ L.divisors, a e d = 0) → e = 0
  weight : ∀ e, ∑ d ∈ L.divisors, a e d = 0
  rank : Module.finrank ℤ Exponents = Module.finrank ℤ Divisors
  raw : openDiv.ker →+ (ℕ → ℤ_[ℓ])
  constant : ∀ c, cusp c = 0 → ∀ n > 0, raw c n = 0
  etaCoeff : ∀ e n, 0 < n → raw (eta e) n = (etaExponent L (a e) n : ℤ_[ℓ])
  reduce : ∀ u : openDiv.ker, ∀ n > 0, pat u n = PadicInt.toZMod (raw u n)

namespace UnitLatticeComparison

variable {ℓ L : ℕ} [Fact ℓ.Prime] {F Y : Type*} [AddCommGroup F] [AddCommGroup Y]
    {openDiv : F →+ Y} {pat : F →+ (ℕ → ZMod ℓ)}

private theorem conclusions (S : UnitLatticeComparison ℓ L openDiv pat) (hL : 0 < L)
    (u : F) (hu : openDiv u = 0) :
    (∀ n > 0, pat u n = pat u (n.gcd L)) ∧ (∀ n > 0, L ∣ n → pat u n = 0) := by
  let _ := S.divisorGroup
  let _ := S.exponentGroup
  let _ := S.divisorFree
  let _ := S.divisorFinite
  exact unitShape_of_eta_lattice hL openDiv S.cusp S.eta S.a S.faithful S.weight S.rank
    S.raw pat S.constant S.etaCoeff S.reduce u hu

/-- Every rational unit has gcd pattern when these lattice and coefficient inputs hold. -/
theorem shape (S : UnitLatticeComparison ℓ L openDiv pat) (hL : 0 < L)
    (u : F) (hu : openDiv u = 0) : ∀ n > 0, pat u n = pat u (n.gcd L) :=
  (S.conclusions hL u hu).1

/-- A unit's pattern vanishes on multiples of the full level. -/
theorem vanishes (S : UnitLatticeComparison ℓ L openDiv pat) (hL : 0 < L)
    (u : F) (hu : openDiv u = 0) : ∀ n > 0, L ∣ n → pat u n = 0 :=
  (S.conclusions hL u hu).2

/-- One non-base index for each divisor of the level other than one. -/
abbrev NonbaseDivisor (L : ℕ) := {d // d ∈ L.divisors.erase 1}

/-- Exponent of η(kz) in the ratio Δ(dz)/Δ(z). -/
def deltaRatioExponent {L : ℕ} (d : NonbaseDivisor L) (k : ℕ) : ℤ :=
  (if k = d.val then 24 else 0) - (if k = 1 then 24 else 0)

private theorem deltaRatio_weight {L : ℕ} (hL : 0 < L) (d : NonbaseDivisor L) :
    ∑ k ∈ L.divisors, deltaRatioExponent d k = 0 := by
  have h1 : 1 ∈ L.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hL.ne'⟩
  simp [deltaRatioExponent, Finset.sum_sub_distrib, h1, (Finset.mem_erase.mp d.property).2]

/-- Euler exponent of Δ(dz)/Δ(z). Its value is zero at multiples of d and −24 elsewhere. -/
theorem deltaRatio_etaExponent {L : ℕ} (hL : 0 < L) (d : NonbaseDivisor L) (n : ℕ) :
    etaExponent L (deltaRatioExponent d) n = (if d.val ∣ n then 24 else 0) - 24 := by
  have h1 : 1 ∈ L.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hL.ne'⟩
  simp [etaExponent, deltaRatioExponent, Finset.sum_sub_distrib, h1,
    (Finset.mem_erase.mp d.property).2]

/-- The ratios Δ(dz)/Δ(z) suffice for the comparison. The compact divisor is
recorded on each non-base cusp orbit of denominator d. Vanishing of all these
coordinates implies that the remaining orbit has order zero by degree zero.
Only the coefficient formula for each individual ratio is needed. -/
noncomputable def ofDeltaRatios (hL : 0 < L)
    (cusp : openDiv.ker →+ (NonbaseDivisor L → ℤ))
    (ratio : NonbaseDivisor L → openDiv.ker)
    (raw : openDiv.ker →+ (ℕ → ℤ_[ℓ]))
    (constant : ∀ c, cusp c = 0 → ∀ n > 0, raw c n = 0)
    (coeffRatio : ∀ d n, 0 < n →
      raw (ratio d) n = (((if d.val ∣ n then 24 else 0) - 24 : ℤ) : ℤ_[ℓ]))
    (reduce : ∀ u : openDiv.ker, ∀ n > 0, pat u n = PadicInt.toZMod (raw u n)) :
    UnitLatticeComparison ℓ L openDiv pat where
  Divisors := NonbaseDivisor L → ℤ
  Exponents := NonbaseDivisor L → ℤ
  cusp := cusp
  eta := (Fintype.linearCombination ℤ ratio).toAddMonoidHom
  a e k := ∑ i, e i * deltaRatioExponent i k
  faithful e he := by
    funext i
    have h := he i (Finset.mem_erase.mp i.property).2
    have hi1 := (Finset.mem_erase.mp i.property).1
    have hc (j : NonbaseDivisor L) : (i : ℕ) = j.val ↔ j = i :=
      ⟨fun h => Subtype.ext h.symm, fun h => h ▸ rfl⟩
    simpa [deltaRatioExponent, hi1, hc, mul_ite] using h
  weight e := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, deltaRatio_weight hL]
  rank := rfl
  raw := raw
  constant := constant
  etaCoeff e n hn := by
    change raw (∑ i, e i • ratio i) n = _
    simp only [map_sum, map_zsmul, Finset.sum_apply]
    unfold etaExponent
    rw [Finset.sum_comm, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change e i • raw (ratio i) n = _
    rw [zsmul_eq_mul, coeffRatio i n hn, ← Finset.mul_sum, Int.cast_mul,
      ← deltaRatio_etaExponent hL i n]
    rfl
  reduce := reduce

end UnitLatticeComparison

end OggCES.J0
