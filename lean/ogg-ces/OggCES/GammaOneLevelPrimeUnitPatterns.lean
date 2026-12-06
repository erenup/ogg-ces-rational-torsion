import OggCES.GammaOneYangGeometricOrders
import OggCES.GammaOnePrimeOddPatterns
import OggCES.GammaOneYangUnitPresentation

/-! # The mod-p Euler patterns of rational modular units at level p -/

noncomputable section
namespace OggCES.J1.Yang
open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation

private theorem coprime_twelve {p : ℕ} (hp : p.Prime) (large : 5 ≤ p) : p.Coprime 12 := by
  have two := (Nat.coprime_primes Nat.prime_two hp).2 (show 2 ≠ p by omega)
  have three := (Nat.coprime_primes Nat.prime_three hp).2 (show 3 ≠ p by omega)
  exact ((two.mul_left two).mul_left three).symm

private theorem squareMoment_cast (p : ℕ) (m : ℕ → ℤ) :
    ((squareMoment p m : ℤ) : ZMod p) = ∑ g ∈ indices p, (g : ZMod p)^2*(m g : ZMod p) := by
  simp [squareMoment,moment]

/-- The image of Yang's integral exponent lattice modulo its own prime level
is exactly the hyperplane cut out by the quadratic moment. -/
theorem level_prime_lattice_iff {p : ℕ} [Fact p.Prime] (large : 5 ≤ p) (c : ℕ → ZMod p) :
    (∃ m : ℕ → ℤ, YangLattice p m ∧ ∀ i ∈ indices p, (m i : ZMod p) = c i) ↔
      ∑ i ∈ indices p, (i : ZMod p)^2*c i = 0 := by
  constructor
  · rintro ⟨m,lattice,match_⟩
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (squareMoment p m) p).mpr lattice.2
    rw [squareMoment_cast] at zero
    refine Eq.trans ?_ zero
    exact Finset.sum_congr rfl (fun i hi => congrArg (fun x : ZMod p => (i : ZMod p)^2*x) (match_ i hi).symm)
  · intro zero
    have hp := (Fact.out : p.Prime)
    have nz : (12 : ZMod p) ≠ 0 := fun h => hp.coprime_iff_not_dvd.mp (coprime_twelve hp large)
      ((ZMod.natCast_eq_zero_iff 12 p).mp h)
    let m (i : ℕ) : ℤ := 12 * ((12 : ZMod p)⁻¹*c i).val
    have value (i : ℕ) : (m i : ZMod p) = c i := by
      simp only [m,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val,
        ← mul_assoc,mul_inv_cancel₀ nz,one_mul]
    refine ⟨m,⟨?_,?_⟩,fun i _ => value i⟩
    · simp only [total,moment,one_mul]
      exact Finset.dvd_sum (fun i _ => ⟨_,rfl⟩)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [squareMoment_cast,value] using zero

private theorem representative_self {p i : ℕ} (hi : i ∈ indices p) : representative p i = i := by
  have bounds := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((p-1)/2) from hi)
  unfold representative
  rw [Nat.mod_eq_of_lt (by omega : i < p),min_eq_left (by omega)]

variable {p : ℕ} [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F

/-- Every rational modular unit of prime level has quadratic moment zero
in residue characteristic p. Constants are included. -/
theorem modular_unit_square_moment_zero (large : 5 ≤ p) (u : Fˣ)
    (unit : ∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → w.ord (ι u.val) = 0) :
    ∑ i ∈ indices p, (i : ZMod p)^2 * Fourier.pattern p p (.ofMul u) i = 0 := by
  have hp := (Fact.out : p.Prime)
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨m,c,eqn⟩ := rational_modular_unit_presentation odd (coprime_twelve hp large) u unit
  apply (level_prime_lattice_iff large _).mp
  refine ⟨m.val,m.property.1,fun i hi => ?_⟩
  have bounds := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((p-1)/2) from hi)
  have away : ¬p ∣ i := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [eqn,ofMul_mul,map_add,rational_scalar_pattern,zero_add]
  change (m.val i : ZMod p) = Fourier.pattern p p (.ofMul (rationalFunction p odd m.val m.property.1)) i
  rw [rationalFunction_pattern_at p p odd _ _ (by omega),if_neg away,representative_self hi]

/-- Exact characterization of the residue data realized by a rational modular
unit in level characteristic. The constructed unit has zero Euler exponents
at every positive multiple of p. -/
theorem level_prime_unit_realization_iff (large : 5 ≤ p) (c : ℕ → ZMod p) :
    (∃ u : Fˣ, (∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → w.ord (ι u.val) = 0) ∧
      ∀ n > 0, Fourier.pattern p p (.ofMul u) n = if p ∣ n then 0 else c (representative p n)) ↔
      ∑ i ∈ indices p, (i : ZMod p)^2*c i = 0 := by
  constructor
  · rintro ⟨u,unit,values⟩
    refine Eq.trans ?_ (modular_unit_square_moment_zero large u unit)
    apply Finset.sum_congr rfl
    intro i hi
    have bounds := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((p-1)/2) from hi)
    have away : ¬p ∣ i := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [values i (by omega),if_neg away,representative_self hi]
  · intro zero
    obtain ⟨m,lattice,values⟩ := (level_prime_lattice_iff large c).mpr zero
    have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    refine ⟨rationalFunction p odd m lattice,rationalFunction_open_unit p odd m lattice,fun n pos => ?_⟩
    rw [rationalFunction_pattern_at p p odd m lattice pos]
    split_ifs with away
    · rfl
    · exact values _ (representative_spec odd away).1

/-- For a rational function with p-divisible open divisor, agreement with
a modular unit off multiples of p is equivalent to one explicit moment of
its first (p−1)/2 Euler exponents. -/
theorem open_function_unit_match_iff (large : 5 ≤ p) (f : Fˣ) (div : OpenDivisible p p f) :
    (∃ u : Fˣ, (∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → w.ord (ι u.val) = 0) ∧
      ∀ n > 0, ¬p ∣ n → Fourier.pattern p p (.ofMul u) n = Fourier.pattern p p (.ofMul f) n) ↔
      ∑ i ∈ indices p, (i : ZMod p)^2 * Fourier.pattern p p (.ofMul f) i = 0 := by
  constructor
  · rintro ⟨u,unit,values⟩
    refine Eq.trans ?_ (modular_unit_square_moment_zero large u unit)
    apply Finset.sum_congr rfl
    intro i hi
    have bounds := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((p-1)/2) from hi)
    rw [values i (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
  · intro zero
    obtain ⟨u,unit,values⟩ := (level_prime_unit_realization_iff large (Fourier.pattern p p (.ofMul f))).mpr zero
    obtain ⟨c,rel⟩ := prime_residue_pattern_odd large (by omega : 2 < p) f div
    refine ⟨u,unit,fun n pos away => ?_⟩
    have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have hi := (representative_spec odd away).1
    have bounds := Finset.mem_Icc.mp (show representative p n ∈ Finset.Icc 1 ((p-1)/2) from hi)
    have indexAway : ¬p ∣ representative p n := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [values n pos,if_neg away,rel n pos ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr away).symm,
      rel _ (by omega) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr indexAway).symm,representative_self hi]

/-- On a rational modular unit, the level multiples have zero pattern, and
the unweighted residue sum records twelve times the normalized order at zero. -/
theorem modular_unit_boundary_pattern (large : 5 ≤ p) (u : Fˣ)
    (unit : ∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → w.ord (ι u.val) = 0) :
    (∀ n > 0, p ∣ n → Fourier.pattern p p (.ofMul u) n = 0) ∧
    (∑ i ∈ indices p, Fourier.pattern p p (.ofMul u) i) =
      12*((fourierCuspPlace p ModularGroup.S).ord (ι u.val) : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨m,c,eqn⟩ := rational_modular_unit_presentation odd (coprime_twelve hp large) u unit
  let h := rationalFunction p odd m.val m.property.1
  have same : Fourier.pattern p p (.ofMul u) = Fourier.pattern p p (.ofMul h) := by
    rw [eqn,ofMul_mul,map_add,rational_scalar_pattern,zero_add]
    rfl
  have value (n : ℕ) (pos : 0 < n) := (congrFun same n).trans
    (rationalFunction_pattern_at p p odd m.val m.property.1 pos)
  refine ⟨fun n hn hd => (value n hn).trans (if_pos hd),?_⟩
  let w := fourierCuspPlace p ModularGroup.S
  have const : ι (c.val : F) = algebraMap (AlgebraicClosure ℚ) (x1FunctionFieldBar p) (c.val : AlgebraicClosure ℚ) := by
    rw [map_ratCast,map_ratCast]
  have nc : (c.val : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast c.ne_zero
  have ord : w.ord (ι u.val) = w.ord (ι h.val) := by
    change geometricOrderHom w (.ofMul u) = _
    rw [eqn,ofMul_mul,map_add]
    change w.ord (ι (c.val : F)) + w.ord (ι h.val) = _
    rw [const,ConstantReduction.ord_algebraMap w nc,zero_add]
  have boundary := yang_order_at_fourier_cusp large odd m.val m.property.1 ModularGroup.S
  change 12*((p.gcd 1 : ℕ) : ℤ)*w.ord (ι h.val) = cuspNumerator p (p.gcd 1) 0 m.val at boundary
  have sumInt : 12*w.ord (ι u.val) = ∑ i ∈ indices p, m.val i := by
    rw [ord]
    simpa [cuspNumerator,bernoulliNumerator] using boundary
  refine Eq.trans (Finset.sum_congr rfl (g := fun i => (m.val i : ZMod p)) ?_) ?_
  · intro i hi
    have bounds := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((p-1)/2) from hi)
    rw [value i (by omega),if_neg (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),representative_self hi]
  · simpa using congrArg (Int.castRingHom (ZMod p)) sumInt.symm

end OggCES.J1.Yang

