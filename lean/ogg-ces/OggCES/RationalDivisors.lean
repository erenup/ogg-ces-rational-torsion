import OggCES.AnalyticUnitShape
import OggCES.GammaZeroCusps
import OggCES.CyclotomicAction
import Mathlib.Data.Finsupp.Weight

/-! # Geometric divisors fixed by the absolute Galois group

A compact divisor is given by its finitely supported coefficients on the open
curve and its coefficients on the finite set of geometric cusps. Its degree
is the sum of all geometric coefficients. The rational cusp of denominator
one gives an additive section of restriction on degree-zero rational divisors.
-/

section
noncomputable section

namespace OggCES.J0.RationalDivisors

open scoped MatrixGroups
abbrev Galois := Gal(AlgebraicClosure ℚ/ℚ)

/-- The finite cyclotomic character of the absolute Galois group is onto.
The embedding of the cyclotomic field into the fixed closure is chosen here. -/
def cyclotomicCharacter (N : ℕ) [NeZero N] :
    {χ : Galois →* (ZMod N)ˣ // Function.Surjective χ} := by
  let E := CyclotomicField N ℚ
  letI : NeZero (N : ℚ) := ⟨by exact_mod_cast NeZero.ne N⟩
  letI : IsCyclotomicExtension {N} ℚ E := CyclotomicField.isCyclotomicExtension N ℚ
  letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois {N} ℚ E
  let i : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  letI : Algebra E (AlgebraicClosure ℚ) := i.toRingHom.toAlgebra
  letI : IsScalarTower ℚ E (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ (i.commutes x).symm)
  let : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨AlgebraicClosure.isAlgClosed _, AlgebraicClosure.isAlgebraic _⟩
  let : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal _ _
  let e := IsCyclotomicExtension.autEquivPow E (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))
  exact ⟨e.toMonoidHom.comp (AlgEquiv.restrictNormalHom E),
    e.surjective.comp (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ))⟩

/-- Finitely supported divisors invariant under Galois on the geometric open points. -/
def openDivisors (X : Type*) [MulAction Galois X] : AddSubgroup (X →₀ ℤ) where
  carrier := {d | ∀ (σ : Galois) x, d (σ • x) = d x}
  zero_mem' := by simp
  add_mem' ha hb g x := by simp [ha g x, hb g x]
  neg_mem' ha g x := by simp [ha g x]

/-- Galois-invariant divisors on the finite set of geometric cusps. -/
def boundary (N : ℕ) [NeZero N] : AddSubgroup (GammaZeroCusps N → ℤ) where
  carrier := {a | ∀ (σ : Galois) x, a (cyclotomicCusp ((cyclotomicCharacter N).1 σ) x) = a x}
  zero_mem' := by simp
  add_mem' ha hb g x := by simp [ha g x, hb g x]
  neg_mem' ha g x := by simp [ha g x]

variable {N : ℕ} [NeZero N]

theorem boundary_cyclotomic (a : boundary N) (u : (ZMod N)ˣ) (x : GammaZeroCusps N) :
    a.val (cyclotomicCusp u x) = a.val x := by
  obtain ⟨σ, rfl⟩ := (cyclotomicCharacter N).2 u
  exact a.property σ x

/-- The boundary component at denominator one is a single geometric point. -/
def denominatorOne (N : ℕ) [NeZero N] : LevelDivisors N :=
  ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, NeZero.ne _⟩⟩

def baseCusp (N : ℕ) [NeZero N] : GammaZeroCusps N := cuspOfLabel ⟨denominatorOne N, 1⟩

theorem denominator_eq_one_iff (x : GammaZeroCusps N) :
    orbitDenominator x = denominatorOne N ↔ x = baseCusp N := by
  obtain ⟨⟨s,a⟩,rfl⟩ := cuspOfLabel_bijective.2 x
  simp only [orbitDenominator, gammaZeroCuspEquiv_cuspOfLabel]
  constructor
  · rintro rfl
    have hs : Subsingleton (CuspResidue N (denominatorOne N)) := by
      change Subsingleton (ZMod ((N/1).gcd 1))ˣ
      rw [Nat.gcd_one_right]
      infer_instance
    rw [hs.elim a 1]
    rfl
  · intro h
    simpa [baseCusp] using congrArg (fun y ↦ (gammaZeroCuspEquiv N y).1) h

@[simp] theorem fixed_baseCusp (u : (ZMod N)ˣ) :
    cyclotomicCusp u (baseCusp N) = baseCusp N := by
  apply (denominator_eq_one_iff _).mp
  rw [orbitDenominator_cyclotomicCusp]
  exact (denominator_eq_one_iff _).mpr rfl

/-- Total degree in the open and boundary coordinates. -/
def degree (N : ℕ) [NeZero N] (X : Type*) [MulAction Galois X] :
    (openDivisors X × boundary N) →+ ℤ where
  toFun d := d.1.val.degree + ∑ x, d.2.val x
  map_zero' := by simp
  map_add' a b := by
    change Finsupp.degree (a.1.val + b.1.val) + ∑ x, (a.2.val x + b.2.val x) = _
    rw [map_add, Finset.sum_add_distrib]
    abel

abbrev compact (N : ℕ) [NeZero N] (X : Type*) [MulAction Galois X] := (degree N X).ker

variable {X : Type*} [MulAction Galois X]

def restrict (N : ℕ) [NeZero N] (X : Type*) [MulAction Galois X] : compact N X →+ openDivisors X :=
  (AddMonoidHom.fst _ _).comp (degree N X).ker.subtype

def orders (N : ℕ) [NeZero N] (X : Type*) [MulAction Galois X] : compact N X →+ (GammaZeroCusps N → ℤ) :=
  (boundary N).subtype.comp ((AddMonoidHom.snd _ _).comp (degree N X).ker.subtype)

def baseDivisor (N : ℕ) [NeZero N] (z : ℤ) : boundary N := by
  classical
  refine ⟨fun x ↦ if orbitDenominator x = denominatorOne N then z else 0, ?_⟩
  intro σ x
  simp only [orbitDenominator_cyclotomicCusp]

private theorem baseDivisor_sum (z : ℤ) : ∑ x, (baseDivisor N z).val x = z := by
  classical
  change ∑ x, (if orbitDenominator x = denominatorOne N then z else 0) = z
  simp [denominator_eq_one_iff]

/-- Lift an open divisor by subtracting its degree times the rational cusp. -/
def extend (N : ℕ) [NeZero N] (X : Type*) [MulAction Galois X] :
    openDivisors X →+ compact N X where
  toFun d := ⟨(d, baseDivisor N (-d.val.degree)), by
    change d.val.degree + ∑ x, (baseDivisor N (-d.val.degree)).val x = 0
    rw [baseDivisor_sum, add_neg_cancel]⟩
  map_zero' := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    funext x
    simp [baseDivisor]
  map_add' a b := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    funext x
    change (if _ then -Finsupp.degree (a.val + b.val) else 0) =
      (if _ then -a.val.degree else 0) + (if _ then -b.val.degree else 0)
    split <;> simp [*, add_comm]

@[simp] theorem restrict_extend (d : openDivisors X) : restrict N X (extend N X d) = d := rfl

theorem restrict_surjective : Function.Surjective (restrict N X) :=
  fun d ↦ ⟨extend N X d, rfl⟩

theorem detects (d : compact N X) (hd : restrict N X d = 0) (ho : orders N X d = 0) : d = 0 :=
  Subtype.ext (Prod.ext hd (Subtype.ext ho))

theorem sum_orders (d : compact N X) (hd : restrict N X d = 0) : ∑ x, orders N X d x = 0 := by
  have eqn := d.property
  change d.val.1.val.degree + ∑ x, orders N X d x = 0 at eqn
  change d.val.1 = 0 at hd
  simpa [hd] using eqn

theorem rational_orders (d : compact N X) (u : (ZMod N)ˣ) (x : GammaZeroCusps N) :
    orders N X d (cyclotomicCusp u x) = orders N X d x := boundary_cyclotomic _ u x

/-- Rational compact divisors have one common coefficient on each complete
denominator orbit, computed from the representative of residue one. -/
theorem orders_by_denominator (d : compact N X) (x : GammaZeroCusps N) :
    orders N X d x = orders N X d (cuspOfLabel ⟨orbitDenominator x, 1⟩) := by
  obtain ⟨u,hu⟩ := (exists_cyclotomicCusp_eq_iff x (cuspOfLabel ⟨orbitDenominator x,1⟩)).mpr
    (by simp [orbitDenominator])
  exact hu ▸ (rational_orders d u x).symm

/-- Matching valuations of a represented function supply the denominator
condition for the analytic modular-unit theorem. -/
theorem hasCuspOrders (d : compact N X) (H : UpperHalfPlane → ℂ)
    (mer : ∀ g, MeromorphicAt (cuspGerm N H g) 0)
    (ord : ∀ g, meromorphicOrderAt (cuspGerm N H g) 0 =
      (orders N X d (gammaZeroCusp N g) : ℤ)) :
    ∃ y : LevelDivisors N → ℤ, ∀ g, HasCuspOrder N H g (y (cuspLevelDivisor N (NeZero.pos _) g)) := by
  refine ⟨fun s ↦ orders N X d (cuspOfLabel ⟨s,1⟩),fun g ↦ ⟨mer g, ?_⟩⟩
  rw [ord, ← orbitDenominator_matrix]
  exact congrArg _ (orders_by_denominator d _)

variable {p : ℕ} [Fact p.Prime] {F : Type*} [AddCommGroup F]
  (principal : F →+ compact N X) {pat : F →+ (ℕ → ZMod p)}

/-- Build the cusp comparison of the compact-divisor presentation from an
analytic rational lifting and equality of the analytic and algebraic orders. -/
def cuspComparison (A : LargePrime.AnalyticComparison p N ((restrict N X).comp principal) pat)
    (atCusp : ∀ f H, A.represents f H → ∀ g : SL(2,ℤ),
      meromorphicOrderAt (UpperHalfPlane.cuspFunction (gammaZeroCuspWidth N g)
        (fun z : UpperHalfPlane ↦ H (g • z))) 0 = (orders N X (principal f) (gammaZeroCusp N g) : ℤ)) :
    CuspDivisorComparison N principal (restrict N X) :=
  CuspDivisorComparison.ofAnalytic A (orders N X) detects sum_orders (fun d _ ↦ rational_orders d) atCusp

open UpperHalfPlane Filter
open scoped Manifold Topology

universe uPoint uF uY

/-- Geometric open points, their Galois action, the principal divisor, and
the comparison of cusp orders with meromorphic Fourier orders. -/
structure CurvePresentation (p N : ℕ) [Fact p.Prime] [NeZero N]
    {F : Type uF} {Y : Type uY} [AddCommGroup F] [AddCommGroup Y]
    (v : F →+ Y) (expansion : F →+ Additive (Weierstrass.Frac p)ˣ)
    extends LargePrime.FourierComparison p N v expansion where
  Point : Type uPoint
  [action : MulAction Galois Point]
  openEquiv : openDivisors Point ≃+ Y
  principal : F →+ compact N Point
  divisor_eq : ∀ f, openEquiv (RationalDivisors.restrict N Point (principal f)) = v f
  unitValue : ∀ f, v f = 0 → ∃ H : ℍ → ℂ, represents f H ∧ MDiff H ∧ (∀ z, H z ≠ 0) ∧
    (∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, H (g • z) = H z) ∧
    ∀ g, MeromorphicAt (cuspGerm N H g) 0
  atCusp : ∀ f H, represents f H → ∀ g, meromorphicOrderAt (cuspGerm N H g) 0 =
    (orders N Point (principal f) (gammaZeroCusp N g) : ℤ)

attribute [instance] CurvePresentation.action

namespace CurvePresentation

variable {p N : ℕ} [Fact p.Prime] [NeZero N]
    {F : Type uF} {Y : Type uY} [AddCommGroup F] [AddCommGroup Y]
    {v : F →+ Y} {expansion : F →+ Additive (Weierstrass.Frac p)ˣ}
    (C : CurvePresentation.{uPoint,uF,uY} p N v expansion)

abbrev Div := compact N C.Point

def restrict : C.Div →+ Y := C.openEquiv.toAddMonoidHom.comp (RationalDivisors.restrict N C.Point)

theorem restrict_surjective : Function.Surjective C.restrict :=
  C.openEquiv.surjective.comp RationalDivisors.restrict_surjective

@[simp] theorem open_principal (f : F) : C.restrict (C.principal f) = v f := C.divisor_eq f

def analyticUnits : LargePrime.AnalyticUnitShape p N v expansion where
  toFourierComparison := C.toFourierComparison
  unitValue f hf := by
    obtain ⟨H,h,hol,nz,inv,mer⟩ := C.unitValue f hf
    exact ⟨H,h,hol,nz,inv,fun _ ↦ hasCuspOrders (C.principal f) H mer (C.atCusp f H h)⟩

def cusps : CuspDivisorComparison N C.principal C.restrict := by
  let cmp : LargePrime.AnalyticComparison p N (C.restrict.comp C.principal)
      ((Weierstrass.pattern p).comp expansion) := {
    represents := C.represents
    rationalLift := C.rationalLift
    open_divisor := fun f H h hol nz ↦ (C.open_principal f).trans (C.open_divisor f H h hol nz)
    integral_expansion := C.analyticUnits.toAnalyticComparison.integral_expansion }
  have unrestrict (d : C.Div) (hd : C.restrict d = 0) : RationalDivisors.restrict N C.Point d = 0 :=
    C.openEquiv.injective (hd.trans (map_zero C.openEquiv).symm)
  exact CuspDivisorComparison.ofAnalytic cmp (orders N C.Point)
    (fun d hd ↦ detects d (unrestrict d hd)) (fun d hd ↦ sum_orders d (unrestrict d hd))
    (fun d _ ↦ rational_orders d) (fun f H h g ↦ C.atCusp f H h g)

/-- A rational function with zero compact divisor is constant on the
upper half plane. Its Fourier fraction therefore has zero Euler pattern. -/
theorem constant_pattern (f : F) (hf : C.principal f = 0) :
    ((Weierstrass.pattern p).comp expansion) f = 0 := by
  have ho : v f = 0 := by rw [← C.open_principal, hf, map_zero]
  obtain ⟨H,h,hol,nz,inv,mer⟩ := C.unitValue f ho
  obtain ⟨c,rfl⟩ := eq_const_of_nonnegative_cusp_orders (NeZero.pos N) hol inv (fun g ↦ ⟨mer g, by
    rw [C.atCusp f H h g,hf,map_zero]
    exact le_rfl⟩)
  have hc : c ≠ 0 := nz UpperHalfPlane.I
  have fn : (fun z : ℍ ↦ Function.const ℍ c z / (c * (Function.Periodic.qParam 1 z)^(0 : ℤ))) = 1 := by
    funext z
    simp [hc]
  have cusp : cuspFunction 1 (1 : ℍ → ℂ) = 1 := by
    ext q
    rcases eq_or_ne q 0 with rfl | hq
    · simpa [cuspFunction, Function.Periodic.cuspFunction] using! tendsto_const_nhds.limUnder_eq
    · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero 1 _ hq]
  have la := C.laurent f _ h c 0 1 hc (by simp)
    (by rw [fn,cusp]; exact analyticAt_const)
    (by rw [fn, qExpansion_one]; simp)
  have hu := Weierstrass.unitPart_of_laurent 0 1 (by simp) la
  change EulerRoot.pattern p (Weierstrass.unitPart (expansion f).toMul).val = 0
  rw [hu,Units.val_one,map_one]
  exact (EulerRoot.padic_root_iff_pattern_zero p 1 (by simp)).mp ⟨1, by simp⟩

end CurvePresentation

end OggCES.J0.RationalDivisors
