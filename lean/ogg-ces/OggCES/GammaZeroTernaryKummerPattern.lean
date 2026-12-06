import OggCES.GammaZeroCubicGeometricDescent
import OggCES.DyadicRationalTwist
import OggCES.SupportedRationalFactor

/-! # Fourier detection of the rational three-torsion of J₀(N) -/

noncomputable section
namespace OggCES.J0.RationalFourier
open AlgebraicCurve ModularCurve IntegralFourier UpstreamModular

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "Fbar" => modularFunctionFieldBar N
local notation "F₀" => modularFunctionFieldFull N
local notation "J" => rationalJZero N

/-- The subgroup of rational Jacobian points killed by three. -/
def rationalThreeTorsion : AddSubgroup J := ((3 : ℕ) • AddMonoidHom.id J).ker

/-- A rational Kummer function defining a geometric divisor three times
a Galois-invariant representative of the prescribed rational point. -/
def PresentsThreePoint (x : J) (u : (jField N)ˣ) : Prop :=
  ∃ D : Divisor.degZero (K := C) (F := Fbar), Pic0.mk D = x.val ∧
    (∀ σ : Gal(C/ℚ), arithmeticGalois F₀ σ • D.val = D.val) ∧
    ∀ v : Place C Fbar, v.ord (geometric N u.val) = 3*D.val v

private theorem exists_presentation (x : rationalThreeTorsion N) :
    ∃ u : (jField N)ˣ, PresentsThreePoint N x.val u ∧
      ∀ n > 0, fourierPattern 3 N (Additive.ofMul u) n =
        fourierPattern 3 N (Additive.ofMul u) (levelPart N n) := by
  have kill : (3 : ℕ) • x.val = 0 := x.property
  have k : (3 : ℕ)^1 • x.val.val = 0 := by
    rw [pow_one]
    exact ((rationalJZero N).subtype.map_nsmul 3 x.val).symm.trans
      ((congrArg (rationalJZero N).subtype kill).trans (map_zero _))
  obtain ⟨D, rep, fixed, u, ord, pattern, _⟩ :=
    exists_primary_fourier_open_orders N (ℓ := 3) (by decide) x.val.val x.val.property 1 k
  refine ⟨u, ⟨D, rep, fixed, fun v => ?_⟩, pattern⟩
  simpa only [pow_one, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] using (ord v).symm

theorem PresentsThreePoint.mul {x y : J} {u v : (jField N)ˣ}
    (hx : PresentsThreePoint N x u) (hy : PresentsThreePoint N y v) :
    PresentsThreePoint N (x+y) (u*v) := by
  obtain ⟨D, dx, df, du⟩ := hx
  obtain ⟨B, by', bf, bv⟩ := hy
  refine ⟨D+B, ?_, ?_, ?_⟩
  · change (QuotientAddGroup.mk' _) (D+B) = x.val+y.val
    rw [map_add, show (QuotientAddGroup.mk' _) D = x.val from dx, show (QuotientAddGroup.mk' _) B = y.val from by']
  · intro σ
    change _ • (D.val+B.val) = D.val+B.val
    rw [smul_add, df, bf]
  · intro w
    change w.ord (geometric N (u.val*v.val)) = 3*(D.val w+B.val w)
    rw [map_mul, w.ord_mul ((map_ne_zero _).mpr u.ne_zero) ((map_ne_zero _).mpr v.ne_zero), du, bv, mul_add]

/-- Two rational Kummer functions presenting the same rational point differ
by a rational scalar and a rational cube, so their ternary patterns agree. -/
theorem PresentsThreePoint.pattern_eq {x : J} {u v : (jField N)ˣ}
    (hu : PresentsThreePoint N x u) (hv : PresentsThreePoint N x v) :
    fourierPattern 3 N (Additive.ofMul u) = fourierPattern 3 N (Additive.ofMul v) := by
  obtain ⟨D, dx, df, du⟩ := hu
  obtain ⟨B, bx, bf, bv⟩ := hv
  let E := fieldEquiv N
  let U := Units.map E.toMonoidHom u
  let V := Units.map E.toMonoidHom v
  obtain ⟨c,h,_,e⟩ := rational_twist_of_equivalent_geometric_divisors N D B df bf (dx.trans bx.symm)
    3 U V du bv
  let c' := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)
  let h' := Additive.ofMul (Units.map E.symm.toMonoidHom h)
  have fac : Additive.ofMul u = c' + (Additive.ofMul v + (3 : ℕ) • h') := by
    apply Additive.toMul.injective
    apply Units.ext
    apply E.injective
    change E u.val = E ((c.val : jField N)*(v.val*(E.symm h.val)^3))
    rw [map_mul, map_mul, map_pow, E.apply_symm_apply, map_ratCast]
    exact e
  have kill : (3 : ℕ) • fourierPattern 3 N h' = 0 := by
    funext n
    change (3 : ℕ) • (fourierPattern 3 N h' n) = 0
    rw [nsmul_eq_mul, Nat.cast_ofNat, show (3 : ZMod 3) = 0 by decide, zero_mul]
  have scalar : fourierPattern 3 N c' = 0 := PadicDisc.rational_constant_pattern 3 N c
  rw [fac, map_add, map_add, map_nsmul, scalar, kill, zero_add, add_zero]

private def representingUnit (x : rationalThreeTorsion N) : (jField N)ˣ := (exists_presentation N x).choose

private theorem representingUnit_spec (x : rationalThreeTorsion N) :
    PresentsThreePoint N x.val (representingUnit N x) := (exists_presentation N x).choose_spec.1

/-- The normalized ternary Euler exponents of the Kummer function, as a
homomorphism defined on J₀(N)(ℚ)[3] for every positive level. -/
def rationalThreePattern : rationalThreeTorsion N →+ (ℕ → ZMod 3) :=
  AddMonoidHom.mk' (fun x => fourierPattern 3 N (Additive.ofMul (representingUnit N x))) (by
    intro x y
    exact (PresentsThreePoint.pattern_eq N (representingUnit_spec N (x+y))
      (PresentsThreePoint.mul N (representingUnit_spec N x) (representingUnit_spec N y))).trans
      (map_add (fourierPattern 3 N) (Additive.ofMul (representingUnit N x)) (Additive.ofMul (representingUnit N y))))

theorem rationalThreePattern_eq_of_presentation (x : rationalThreeTorsion N) (u : (jField N)ˣ)
    (hu : PresentsThreePoint N x.val u) :
    rationalThreePattern N x = fourierPattern 3 N (Additive.ofMul u) :=
  PresentsThreePoint.pattern_eq N (representingUnit_spec N x) hu

/-- These exponents detect rational three-torsion points, even at levels
divisible by nine and at levels with an inert prime divisor. -/
theorem rationalThreePattern_injective : Function.Injective (rationalThreePattern N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x zero
  obtain ⟨D, rep, _, ord⟩ := representingUnit_spec N x
  obtain ⟨h, nh, principal⟩ := principal_third_of_zero_pattern N D.val (representingUnit N x) ord zero
  have trivial : Pic0.mk D = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨geometric N h, (map_ne_zero _).mpr nh, principal⟩
  exact Subtype.ext (Subtype.ext (rep.symm.trans trivial))

/-- For n > 0 the value only depends on the part of n supported on primes
dividing N. This applies to the canonical pattern, independent of presentation. -/
theorem rationalThreePattern_levelPart (x : rationalThreeTorsion N) (n : ℕ) (hn : 0 < n) :
    rationalThreePattern N x n = rationalThreePattern N x (levelPart N n) :=
  (exists_presentation N x).choose_spec.2 n hn

omit [NeZero N] in
private theorem pattern_at_index_zero (u : (jField N)ˣ) : fourierPattern 3 N (Additive.ofMul u) 0 = 0 := rfl

/-- Two rational points killed by three agree if and only if their patterns
agree at all positive integers supported on the prime factors of the level. -/
theorem rationalThree_eq_iff_supported (x y : rationalThreeTorsion N) :
    x = y ↔ ∀ n > 0, (∀ p : ℕ, p.Prime → p ∣ n → p ∣ N) →
      rationalThreePattern N x n = rationalThreePattern N y n := by
  refine ⟨fun h => h ▸ fun _ _ _ => rfl, ?_⟩
  intro compare
  apply rationalThreePattern_injective N
  funext n
  cases n with
  | zero => exact (pattern_at_index_zero N (representingUnit N x)).trans (pattern_at_index_zero N (representingUnit N y)).symm
  | succ n =>
    let l := (n+1).primeFactorsList.filter (· ∣ N)
    have factors (p : ℕ) (hp : p ∈ l) : p.Prime ∧ p ∣ N :=
      ⟨Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1, of_decide_eq_true (List.mem_filter.mp hp).2⟩
    have pos : 0 < l.prod := List.prod_pos (fun p hp => (factors p hp).1.pos)
    have support (p : ℕ) (hp : p.Prime) (div : p ∣ l.prod) : p ∣ N :=
      (factors p (mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
        (fun q hq => Nat.prime_iff.mp (factors q hq).1) div)).2
    exact (rationalThreePattern_levelPart N x _ (Nat.succ_pos n)).trans
      ((compare l.prod pos support).trans (rationalThreePattern_levelPart N y _ (Nat.succ_pos n)).symm)

end OggCES.J0.RationalFourier

