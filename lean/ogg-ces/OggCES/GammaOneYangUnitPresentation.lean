import OggCES.GammaOneYangPrimeDivision

/-! # Yang's presentation of all rational modular units and their divisors -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal
variable {N : ℕ} [NeZero N]
local notation "F" => x1FunctionField N

private theorem exists_yangDivisor_of_orders (odd : Odd N) (cop : N.Coprime 12)
    (D : invariantPoleDivisors N) (f : Additive Fˣ)
    (ord : ∀ v : GeometricPlace N, D.val.val v = geometricOrderHom v f) :
    ∃ m : exponentLattice N, yangDivisor odd m = D := by
  obtain ⟨k,pos,m,hm⟩ := exists_multiple_yangDivisor odd D
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases one : k=1
    · subst k
      exact ⟨m,by simpa using hm⟩
    obtain ⟨p,prime,b,hb⟩ := Nat.exists_prime_and_dvd one
    subst k
    have bpos : 0 < b := (Nat.pos_of_mul_pos_left pos)
    let : Fact p.Prime := ⟨prime⟩
    obtain ⟨n,hn⟩ := prime_divide_yangDivisor odd cop D f ord m hm
    exact ih b (lt_mul_of_one_lt_left bpos prime.one_lt) bpos n hn

/-- Lemma ppunits, at every odd level prime to twelve. Every rational function
without zeros or poles on the open curve is a rational scalar times a Yang unit. -/
theorem rational_modular_unit_presentation (odd : Odd N) (cop : N.Coprime 12) (f : Fˣ)
    (unit : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      v.ord (rationalFunctionHom F f.val) = 0) :
    ∃ m : exponentLattice N, ∃ c : ℚˣ, f = Units.map (algebraMap ℚ F).toMonoidHom c * (rationalUnitHom odd m).toMul := by
  obtain ⟨B,_,fixed,ord⟩ := exists_invariant_principal N f.ne_zero
  let D : invariantPoleDivisors N := ⟨B,fun v hv ↦ (ord v).trans (unit v hv),fixed⟩
  obtain ⟨m,hm⟩ := exists_yangDivisor_of_orders odd cop D (.ofMul f) ord
  refine ⟨m,equal_orders_rational_ratio N f (rationalUnitHom odd m).toMul fun v ↦ ?_⟩
  exact (ord v).symm.trans ((congrArg (fun A : invariantPoleDivisors N ↦ A.val.val v) hm.symm).trans
    (yangDivisor_order odd m v))

/-- The range of the integral Yang divisor map is precisely the group of
Galois-invariant principal cuspidal divisors of degree zero. -/
theorem yangDivisor_range (odd : Odd N) (cop : N.Coprime 12) :
    (yangDivisor odd).range = (invariantClass N).ker := by
  ext D
  constructor
  · rintro ⟨m,rfl⟩
    exact yangDivisor_class odd m
  · intro h
    have principal : Pic0.mk D.val = 0 := congrArg Subtype.val (show invariantClass N D = 0 from h)
    obtain ⟨f,nz,orders⟩ := exists_rational_generator N D.val.val
      ((QuotientAddGroup.eq_zero_iff _).mp principal) D.property.2
    exact exists_yangDivisor_of_orders odd cop D (.ofMul (Units.mk0 f nz)) orders

/-- The divisor map is an additive isomorphism from the exponent lattice to all
principal Galois-invariant cusp divisors. -/
def yangPrincipalEquiv (odd : Odd N) (cop : N.Coprime 12) :
    exponentLattice N ≃+ (invariantClass N).ker :=
  AddEquiv.ofBijective ((yangDivisor odd).codRestrict _ (yangDivisor_class odd)) ⟨
    fun _ _ h ↦ yangDivisor_injective odd (congrArg Subtype.val h),
    fun D ↦ by
      have hr : D.val ∈ (yangDivisor odd).range := (yangDivisor_range odd cop).symm ▸ D.property
      obtain ⟨m,hm⟩ := hr
      exact ⟨m,Subtype.ext hm⟩⟩

@[simp] theorem yangPrincipalEquiv_apply (odd : Odd N) (cop : N.Coprime 12) (m : exponentLattice N) :
    (yangPrincipalEquiv odd cop m).val = yangDivisor odd m := rfl

end OggCES.J1.Yang

