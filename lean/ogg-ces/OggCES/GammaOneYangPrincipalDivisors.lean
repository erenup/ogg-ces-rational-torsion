import OggCES.GammaOneCuspGaloisOrbits
import OggCES.GammaOneYangExponentLattice

/-! # Principal maps and finite index in the invariant cusp lattice -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation
variable {N : ℕ} [NeZero N]
local notation "F" => x1FunctionField N

private def principalOfExponent (odd : Odd N) (m : exponentLattice N) : invariantPoleDivisors N :=
  let f := (rationalUnitHom odd m).toMul
  let e := exists_invariant_principal N f.ne_zero
  ⟨e.choose,fun v hv ↦ (e.choose_spec.2.2 v).trans (rationalFunction_open_unit N odd m.val m.property.1 v hv),
    e.choose_spec.2.1⟩

private theorem principalOfExponent_order (odd : Odd N) (m : exponentLattice N) (v : GeometricPlace N) :
    (principalOfExponent odd m).val.val v = geometricOrderHom v (rationalUnitHom odd m) :=
  (exists_invariant_principal N (rationalUnitHom odd m).toMul.ne_zero).choose_spec.2.2 v

/-- The principal divisor of a Yang product, in the Galois-invariant cusp divisor group. -/
def yangDivisor (odd : Odd N) : exponentLattice N →+ invariantPoleDivisors N :=
  AddMonoidHom.mk' (principalOfExponent odd) (by
    intro m n
    apply Subtype.ext
    apply Subtype.ext
    ext v
    change (principalOfExponent odd (m+n)).val.val v =
      (principalOfExponent odd m).val.val v + (principalOfExponent odd n).val.val v
    rw [principalOfExponent_order, principalOfExponent_order, principalOfExponent_order, map_add, map_add])

theorem yangDivisor_order (odd : Odd N) (m : exponentLattice N) (v : GeometricPlace N) :
    (yangDivisor odd m).val.val v = geometricOrderHom v (rationalUnitHom odd m) :=
  principalOfExponent_order odd m v

theorem yangDivisor_class (odd : Odd N) (m : exponentLattice N) :
    invariantClass N (yangDivisor odd m) = 0 :=
  Subtype.ext (exists_invariant_principal N (rationalUnitHom odd m).toMul.ne_zero).choose_spec.1

private theorem yangDivisor_basis (odd : Odd N) (a : ↥(indices N)) :
    yangDivisor odd (basisExponent a) = principalYangDivisor odd a := by
  apply Subtype.ext
  apply Subtype.ext
  ext v
  exact (yangDivisor_order odd _ v).trans (principalYangDivisor_order odd a v).symm

/-- Every degree-zero invariant cusp divisor at odd level has a positive
multiple that is the principal divisor of an integral Yang product. -/
theorem exists_multiple_yangDivisor (odd : Odd N) (D : invariantPoleDivisors N) :
    ∃ k : ℕ, 0 < k ∧ ∃ m : exponentLattice N, yangDivisor odd m = k • D := by
  obtain ⟨C,inj⟩ := odd_level_cusp_coordinates odd
  obtain ⟨z,nz,t,eqn⟩ := exists_multiple_sum_yang odd C inj D
  let m : exponentLattice N := ∑ a : ↥(indices N), t a • basisExponent a
  have h : yangDivisor odd m = z • D := by
    simpa only [m,map_sum,map_zsmul,yangDivisor_basis] using
      (show (∑ a : ↥(indices N), t a • principalYangDivisor odd a) = z • D from eqn)
  cases z with
  | ofNat k =>
    exact ⟨k,Nat.pos_of_ne_zero (fun e ↦ nz (congrArg Int.ofNat e)),m,by simpa using h⟩
  | negSucc k =>
    refine ⟨k+1,Nat.succ_pos _,-m,?_⟩
    rw [map_neg,h,← neg_zsmul]
    change ((k+1:ℕ):ℤ) • D = (k+1) • D
    exact natCast_zsmul _ _

/-- At a signed representative the Euler exponent of a Yang unit is its
integral exponent reduced modulo the given prime. -/
theorem rationalUnitHom_pattern (odd : Odd N) (m : exponentLattice N) (ℓ : ℕ) [Fact ℓ.Prime]
    {i : ℕ} (hi : i ∈ indices N) :
    Fourier.pattern N ℓ (rationalUnitHom odd m) i = (m.val i : ZMod ℓ) := by
  obtain ⟨lo,hi'⟩ := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((N-1)/2) from hi)
  have lt : i < N := by omega
  have rep : representative N i = i := by
    rw [representative,Nat.mod_eq_of_lt lt,min_eq_left (by omega)]
  exact (rationalFunction_pattern_at N ℓ odd m.val m.property.1 lo).trans
    (by rw [if_neg (Nat.not_dvd_of_pos_of_lt lo lt),rep])

/-- Equal cusp divisors give equal exponents, integrally. -/
theorem yangDivisor_injective (odd : Odd N) : Function.Injective (yangDivisor (N:=N) odd) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  let f := (rationalUnitHom odd m).toMul
  have ord (v : GeometricPlace N) : v.ord (rationalFunctionHom F f.val) =
      v.ord (rationalFunctionHom F (1 : Fˣ).val) := by
    change geometricOrderHom v (rationalUnitHom odd m) = v.ord (rationalFunctionHom F 1)
    rw [← yangDivisor_order,hm,map_one,v.ord_one]
    rfl
  obtain ⟨c,hc⟩ := equal_orders_rational_ratio N f 1 ord
  rw [mul_one] at hc
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ indices N
  · obtain ⟨ℓ,large,prime⟩ := Nat.exists_infinite_primes ((m.val i).natAbs+1)
    let : Fact ℓ.Prime := ⟨prime⟩
    have pat : Fourier.pattern N ℓ (rationalUnitHom odd m) = 0 := by
      change Fourier.pattern N ℓ (.ofMul f) = 0
      rw [hc,rational_scalar_pattern]
    have zero : (m.val i : ZMod ℓ) = 0 := by
      rw [← rationalUnitHom_pattern odd m ℓ hi,pat]
      rfl
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero)
      (by rw [Int.natAbs_natCast]; omega)
  · exact m.property.2 i hi

end OggCES.J1.Yang

