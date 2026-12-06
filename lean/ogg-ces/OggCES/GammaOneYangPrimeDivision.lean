import OggCES.GammaOneYangPrincipalDivisors

/-! # Dividing the exponent of a rational Yang product by a prime -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation
variable {N : ℕ} [NeZero N]
local notation "F" => x1FunctionField N

/-- Divisibility by a prime of the underlying rational function modulo constants
is detected at each signed representative by its Fourier Euler exponent. -/
theorem prime_dvd_exponents_of_orders {p : ℕ} [Fact p.Prime] (odd : Odd N)
    (m : exponentLattice N) (f : Additive Fˣ)
    (orders : ∀ v : GeometricPlace N, geometricOrderHom v (rationalUnitHom odd m) =
      geometricOrderHom v (p • f)) : ∀ i, (p:ℤ) ∣ m.val i := by
  obtain ⟨c,hc⟩ := equal_orders_rational_ratio N (rationalUnitHom odd m).toMul (p • f).toMul orders
  have pat : Fourier.pattern N p (rationalUnitHom odd m) = 0 := by
    change Fourier.pattern N p (.ofMul (rationalUnitHom odd m).toMul) = 0
    rw [hc,ofMul_mul,map_add,rational_scalar_pattern,zero_add]
    change Fourier.pattern N p (p • f) = 0
    rw [map_nsmul]
    funext i
    change p • Fourier.pattern N p f i = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  intro i
  by_cases hi : i ∈ indices N
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [← rationalUnitHom_pattern odd m p hi,pat]
    rfl
  · rw [m.property.2 i hi]
    exact dvd_zero _

omit [NeZero N] in
/-- If the exponents and the actual order at infinity are divisible by p,
the divided integral vector still satisfies both Yang congruences. -/
theorem divide_exponentLattice {p : ℕ} (pos : 0 < p) (odd : Odd N) (cop : N.Coprime 12)
    (m : exponentLattice N) (entry : ∀ i, (p:ℤ) ∣ m.val i) (lead : (p:ℤ) ∣ infinityOrder N m.val) :
    ∃ n : exponentLattice N, m = p • n := by
  choose n hn using entry
  obtain ⟨a,ha⟩ := lead
  have nz : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr pos.ne'
  have sum_eq : (∑ i ∈ indices N, bernoulliNumerator N i * m.val i) =
      (p:ℤ) * ∑ i ∈ indices N, bernoulliNumerator N i * n i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn i]
    ring
  have lattice : YangLattice N n := by
    apply (yangLattice_iff_integral_leading odd cop n).mpr
    refine ⟨a,mul_left_cancel₀ nz ?_⟩
    rw [← sum_eq,numerator_sum_eq_order odd m.val m.property.1,ha]
    ring
  let b : exponentLattice N := ⟨n,lattice,fun i hi ↦
    (mul_eq_zero.mp ((hn i).symm.trans (m.property.2 i hi))).resolve_left nz⟩
  refine ⟨b,Subtype.ext (funext fun i ↦ ?_)⟩
  change m.val i = p • n i
  simpa only [nsmul_eq_mul] using hn i

/-- Cancellation inside the actual principal cusp lattice. Its proof uses the
Euler exponents at all labels and the order at the rational infinity cusp. -/
theorem prime_divide_yangDivisor {p k : ℕ} [Fact p.Prime] (odd : Odd N) (cop : N.Coprime 12)
    (D : invariantPoleDivisors N) (f : Additive Fˣ)
    (ord : ∀ v : GeometricPlace N, D.val.val v = geometricOrderHom v f)
    (m : exponentLattice N) (mult : yangDivisor odd m = (p*k) • D) :
    ∃ n : exponentLattice N, yangDivisor odd n = k • D := by
  have values (v : GeometricPlace N) : geometricOrderHom v (rationalUnitHom odd m) =
      (p:ℤ)*((k:ℤ)*geometricOrderHom v f) := by
    rw [← yangDivisor_order,mult]
    change ((p*k) • D.val.val) v = _
    rw [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_mul,mul_assoc,ord]
  have orders (v : GeometricPlace N) : geometricOrderHom v (rationalUnitHom odd m) =
      geometricOrderHom v (p • (k • f)) := by
    simpa only [map_nsmul,nsmul_eq_mul] using values v
  have lead : (p:ℤ) ∣ infinityOrder N m.val := by
    refine ⟨(k:ℤ)*geometricOrderHom (infinityPlace N) f,?_⟩
    exact (rationalFunction_infinityOrder odd m.val m.property.1).symm.trans (values (infinityPlace N))
  obtain ⟨n,eqn⟩ := divide_exponentLattice (Fact.out : p.Prime).pos odd cop m
    (prime_dvd_exponents_of_orders odd m (k • f) orders) lead
  refine ⟨n,?_⟩
  rw [eqn,map_nsmul,mul_smul] at mult
  apply Subtype.ext
  apply Subtype.ext
  ext v
  have h := congrArg (fun B : invariantPoleDivisors N ↦ B.val.val v) mult
  change (p • (yangDivisor odd n).val.val) v = (p • (k • D).val.val) v at h
  simp only [Finsupp.smul_apply,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h

end OggCES.J1.Yang

