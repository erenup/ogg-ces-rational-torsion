import OggCES.RationalDivisors
import OggCES.DivisorCriterion
import OggCES.RationalDivisorDescent

/-! # Base change from rational to geometric divisors

A geometric divisor has arbitrary integer coefficients at the open geometric
points and the geometric cusps. The rational degree-zero subgroup embeds by
retaining these coefficients. A compatible extension of rational functions
therefore induces a map on classes and carries cuspidal divisors to cuspidal
divisors.
-/

section

noncomputable section

namespace OggCES.J0.RationalDivisors

/-- The degree on all geometric points, including each individual cusp. -/
def geometricDegree (N : ℕ) [NeZero N] (X : Type*) :
    ((X →₀ ℤ) × (GammaZeroCusps N → ℤ)) →+ ℤ where
  toFun d := d.1.degree + ∑ x, d.2 x
  map_zero' := by simp
  map_add' a b := by
    change Finsupp.degree (a.1+b.1) + ∑ x, (a.2 x+b.2 x) = _
    rw [map_add, Finset.sum_add_distrib]
    abel

/-- All geometric divisors of degree zero, without a Galois invariance condition. -/
abbrev geom (N : ℕ) [NeZero N] (X : Type*) := (geometricDegree N X).ker

/-- Restriction of a geometric divisor to the open locus. -/
def openRestrict (N : ℕ) [NeZero N] (X : Type*) : geom N X →+ (X →₀ ℤ) :=
  (AddMonoidHom.fst _ _).comp (geometricDegree N X).ker.subtype

/-- Base change of rational divisors retains all geometric coefficients. -/
def base (N : ℕ) [NeZero N] (X : Type*) [MulAction Galois X] : compact N X →+ geom N X where
  toFun d := ⟨(d.val.1.val,d.val.2.val),d.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {N : ℕ} [NeZero N] {X : Type*} [MulAction Galois X]

theorem base_injective : Function.Injective (base N X) := by
  intro a b h
  have e := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e)))

@[simp] theorem openRestrict_base (d : compact N X) :
    openRestrict N X (base N X d) = (restrict N X d).val := rfl

@[simp] theorem base_cusp_coeff (d : compact N X) (c : GammaZeroCusps N) :
    (base N X d).val.2 c = orders N X d c := rfl

/-- The image in geometric divisors consists exactly of the invariant divisors. -/
theorem mem_base_range_iff (d : geom N X) :
    d ∈ (base N X).range ↔
      (∀ (σ : Galois) x, d.val.1 (σ • x) = d.val.1 x) ∧
      (∀ (σ : Galois) c, d.val.2 (cyclotomicCusp ((cyclotomicCharacter N).1 σ) c) = d.val.2 c) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val.1.property,a.val.2.property⟩
  · rintro ⟨ho,hc⟩
    exact ⟨⟨(⟨d.val.1,ho⟩,⟨d.val.2,hc⟩),d.property⟩,rfl⟩

/-- Cuspidal support can be checked after extending the divisor. -/
theorem base_support_iff (d : compact N X) :
    openRestrict N X (base N X d) = 0 ↔ restrict N X d = 0 :=
  ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

theorem base_support :
    (restrict N X).ker ≤ (openRestrict N X).ker.comap (base N X) :=
  fun d h ↦ (base_support_iff d).mpr h

variable {F F' : Type*} [AddCommGroup F] [AddCommGroup F']

/-- Extension of principal divisors follows from extension of functions and
compatibility of their orders at points. -/
theorem principal_base_le (principal : F →+ compact N X) (principal' : F' →+ geom N X)
    (lift : F →+ F') (comm : ∀ f, principal' (lift f) = base N X (principal f)) :
    principal.range ≤ principal'.range.comap (base N X) := by
  rintro d ⟨f,rfl⟩
  exact ⟨lift f,comm f⟩

/-- Rational classes becoming cuspidal after extending both functions and
divisors to the geometric points. -/
def geometricCuspidal (principal : F →+ compact N X) (principal' : F' →+ geom N X)
    (lift : F →+ F') (comm : ∀ f, principal' (lift f) = base N X (principal f)) :
    AddSubgroup (compact N X ⧸ principal.range) :=
  OggCES.geometricallyCuspidal principal principal' (openRestrict N X) (base N X)
    (principal_base_le principal principal' lift comm)

/-- Membership can be tested on a single representative by asking whether
its open divisor becomes principal in the geometric function group. -/
theorem mk_mem_geometricCuspidal_iff (principal : F →+ compact N X)
    (principal' : F' →+ geom N X) (lift : F →+ F')
    (comm : ∀ f, principal' (lift f) = base N X (principal f)) (d : compact N X) :
    QuotientAddGroup.mk' principal.range d ∈ geometricCuspidal principal principal' lift comm ↔
      (restrict N X d).val ∈ ((openRestrict N X).comp principal').range :=
  OggCES.mk_mem_cuspidalClasses_iff principal' (openRestrict N X) (base N X d)

open scoped Topology
open Filter

/-- Restricting automorphisms to a finite normal extension is locally constant
at the identity, including after composition with any character. -/
private theorem finite_restriction_kernel {k L E M : Type*} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra k E] [Algebra E L] [IsScalarTower k E L] [Normal k E]
    [FiniteDimensional k E] [Monoid M] (χ : Gal(E/k) →* M) :
    {σ : Gal(L/k) | χ (AlgEquiv.restrictNormalHom E σ) = 1} ∈ 𝓝 1 := by
  let i := IsScalarTower.toAlgHom k E L
  have fd : FiniteDimensional k i.fieldRange := FiniteDimensional.of_injective
    i.equivFieldRange.symm.toLinearEquiv.toLinearMap i.equivFieldRange.symm.injective
  refine (krullTopology_mem_nhds_one_iff k L _).mpr ⟨i.fieldRange,fd,fun σ h ↦ ?_⟩
  have eq : AlgEquiv.restrictNormalHom E σ = 1 := by
    ext x
    apply (algebraMap E L).injective
    exact (σ.restrictNormal_commutes E x).trans
      ((IntermediateField.mem_fixingSubgroup_iff i.fieldRange σ).mp h _ ⟨x, rfl⟩)
  change χ (AlgEquiv.restrictNormalHom E σ) = 1
  rw [eq,map_one]

theorem cyclotomicCharacter_kernel_nhds (N : ℕ) [NeZero N] :
    {σ : Galois | (cyclotomicCharacter N).1 σ = 1} ∈ 𝓝 1 := by
  let E := CyclotomicField N ℚ
  let _ : NeZero (N : ℚ) := ⟨by exact_mod_cast NeZero.ne N⟩
  let _ : IsCyclotomicExtension {N} ℚ E := CyclotomicField.isCyclotomicExtension N ℚ
  let _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {N} ℚ E
  let i : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra E (AlgebraicClosure ℚ) := i.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ E (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ (i.commutes x).symm)
  exact finite_restriction_kernel (k := ℚ) (L := AlgebraicClosure ℚ)
    (IsCyclotomicExtension.autEquivPow E (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))).toMonoidHom

/-- The finite cyclotomic character is continuous into its discrete unit group. -/
theorem cyclotomicCharacter_continuous (N : ℕ) [NeZero N] :
    @Continuous Galois (ZMod N)ˣ _ ⊥ (cyclotomicCharacter N).1 := by
  let _ : TopologicalSpace (ZMod N)ˣ := ⊥
  let _ : DiscreteTopology (ZMod N)ˣ := ⟨rfl⟩
  apply continuous_of_continuousAt_one (cyclotomicCharacter N).1
  rw [ContinuousAt,map_one]
  exact (show (cyclotomicCharacter N).1 =ᶠ[𝓝 (1 : Galois)] fun _ ↦ 1 from
    cyclotomicCharacter_kernel_nhds N).tendsto

@[simp] theorem cyclotomicCusp_one (x : GammaZeroCusps N) : cyclotomicCusp 1 x = x := by
  obtain ⟨⟨s,a⟩,rfl⟩ := cuspOfLabel_bijective.2 x
  simp

theorem cyclotomicCusp_mul (u v : (ZMod N)ˣ) (x : GammaZeroCusps N) :
    cyclotomicCusp (u*v) x = cyclotomicCusp u (cyclotomicCusp v x) := by
  obtain ⟨⟨s,a⟩,rfl⟩ := cuspOfLabel_bijective.2 x
  simp [mul_assoc]

/-- The permutation of the geometric boundary induced by a cyclotomic exponent. -/
def cuspPerm (u : (ZMod N)ˣ) : Equiv.Perm (GammaZeroCusps N) where
  toFun := cyclotomicCusp u
  invFun := cyclotomicCusp u⁻¹
  left_inv x := by simp [← cyclotomicCusp_mul]
  right_inv x := by simp [← cyclotomicCusp_mul]

def actOnGeom {G : Type*} [Group G] [MulAction G X]
    (χ : G →* (ZMod N)ˣ) (g : G) (d : geom N X) : geom N X :=
  ⟨(Finsupp.equivMapDomain (MulAction.toPerm g) d.val.1,fun x ↦ d.val.2 (cuspPerm (χ g)⁻¹ x)), by
    change Finsupp.degree (Finsupp.equivMapDomain _ d.val.1) +
      ∑ x, d.val.2 (cuspPerm (χ g)⁻¹ x) = 0
    rw [Finsupp.equivMapDomain_eq_mapDomain,Finsupp.degree_mapDomain,
      Equiv.sum_comp (cuspPerm (χ g)⁻¹)]
    exact d.property⟩

/-- The natural permutation action on the open and boundary parts of a geometric divisor. -/
@[instance_reducible] def geomAction {G : Type*} [Group G] [MulAction G X]
    (χ : G →* (ZMod N)ˣ) : DistribMulAction G (geom N X) where
  smul := actOnGeom χ
  one_smul d := by
    apply Subtype.ext
    apply Prod.ext
    · ext x
      change d.val.1 ((1:G)⁻¹ • x) = d.val.1 x
      simp
    · ext x
      change d.val.2 (cyclotomicCusp (χ 1)⁻¹ x) = d.val.2 x
      simp
  mul_smul g h d := by
    apply Subtype.ext
    apply Prod.ext
    · ext x
      change d.val.1 ((g*h)⁻¹ • x) = d.val.1 (h⁻¹ • g⁻¹ • x)
      simp [mul_smul]
    · ext x
      change d.val.2 (cyclotomicCusp (χ (g*h))⁻¹ x) =
        d.val.2 (cyclotomicCusp (χ h)⁻¹ (cyclotomicCusp (χ g)⁻¹ x))
      simp [cyclotomicCusp_mul]
  smul_add _ _ _ := by
    apply Subtype.ext
    apply Prod.ext
    · ext; rfl
    · rfl
  smul_zero _ := by
    apply Subtype.ext
    apply Prod.ext
    · ext; rfl
    · rfl

omit [MulAction Galois X] in
/-- If the open points have locally constant Galois orbits, finite support
gives an open stabilizer for each geometric divisor. Cusp coordinates are
fixed on the kernel of the finite cyclotomic character. -/
theorem geom_open_stabilizer {k L : Type*} [Field k] [Field L] [Algebra k L]
    [MulAction Gal(L/k) X] [DistribMulAction Gal(L/k) (geom N X)]
    (toConstants : Gal(L/k) →* Galois) (cont : Continuous toConstants)
    (point : ∀ x : X, {σ : Gal(L/k) | σ • x = x} ∈ 𝓝 1)
    (onOpen : ∀ (σ : Gal(L/k)) (d : geom N X) (x : X), (σ • d).val.1 (σ • x) = d.val.1 x)
    (onCusp : ∀ (σ : Gal(L/k)) (d : geom N X) (x : GammaZeroCusps N),
      (σ • d).val.2 (cyclotomicCusp ((cyclotomicCharacter N).1 (toConstants σ)) x) = d.val.2 x)
    (d : geom N X) : {σ : Gal(L/k) | σ • d = d} ∈ 𝓝 1 := by
  have boundaryFix : ∀ᶠ σ in 𝓝 (1 : Gal(L/k)), (cyclotomicCharacter N).1 (toConstants σ) = 1 :=
    (show Tendsto toConstants (𝓝 1) (𝓝 1) by simpa only [map_one] using (cont.continuousAt (x := 1)).tendsto).eventually
      (cyclotomicCharacter_kernel_nhds N)
  have supportFix : ∀ᶠ σ : Gal(L/k) in 𝓝 1, ∀ x ∈ d.val.1.support, σ • x = x :=
    (eventually_all_finset _).mpr (fun x _ ↦ point x)
  filter_upwards [boundaryFix,supportFix] with σ hc hs
  apply Subtype.ext
  apply Prod.ext
  · ext x
    by_cases hx : x ∈ d.val.1.support
    · simpa only [hs x hx] using onOpen σ d x
    · have hh : σ⁻¹ • x ∉ d.val.1.support := by
        intro mem
        have eq := hs _ mem
        rw [smul_inv_smul] at eq
        exact hx (eq ▸ mem)
      rw [(Finsupp.notMem_support_iff.mp hx), ← smul_inv_smul σ x, onOpen]
      exact Finsupp.notMem_support_iff.mp hh
  · ext x
    simpa only [hc,cyclotomicCusp_one] using onCusp σ d x

/-- For a discrete action, local constancy of the orbit map at a point
provides the point stabilizer used for finitely supported divisors. -/
theorem point_stabilizer_of_continuous {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] (x : X)
    (h : ContinuousAt (fun σ : G ↦ σ • x) 1) : {σ : G | σ • x = x} ∈ 𝓝 1 := by
  exact h ((isOpen_discrete ({x} : Set X)).mem_nhds (by simp))

/-- Descent for the unrestricted geometric divisor model. Smoothness is
tested on geometric open points. The boundary uses its cyclotomic action. -/
def geomFixedDivisorClassEquiv {k L C : Type*} [Field k] [Field L] [Field C]
    [Algebra k L] [Algebra C L] [IsGalois k L] [MulAction Gal(L/k) X]
    [DistribMulAction Gal(L/k) (geom N X)] (A : DivisorDescent.CuspCoordinate k L C (geom N X))
    (toConstants : Gal(L/k) →* Galois) (cont : Continuous toConstants)
    (point : ∀ x : X, {σ : Gal(L/k) | σ • x = x} ∈ 𝓝 1)
    (onOpen : ∀ (σ : Gal(L/k)) (d : geom N X) (x : X), (σ • d).val.1 (σ • x) = d.val.1 x)
    (onCusp : ∀ (σ : Gal(L/k)) (d : geom N X) (x : GammaZeroCusps N),
      (σ • d).val.2 (cyclotomicCusp ((cyclotomicCharacter N).1 (toConstants σ)) x) = d.val.2 x) :
    (DivisorDescent.CuspCoordinate.fixedDivisors k L (geom N X) ⧸ A.basePrincipal.range) ≃+
      A.fixedClasses :=
  A.fixedDivisorClassEquiv_of_open_stabilizers (geom_open_stabilizer toConstants cont point onOpen onCusp)

/-- Class descent with the canonical permutation action on geometric divisors.
Discrete continuity is required only for the original action on open points
and for the restriction of automorphisms to the constant field. -/
def geomFixedDivisorClassEquiv_of_points {k L C : Type*} [Field k] [Field L] [Field C]
    [Algebra k L] [Algebra C L] [IsGalois k L] [MulAction Gal(L/k) X]
    (toConstants : Gal(L/k) →* Galois) (cont : Continuous toConstants)
    (point : ∀ x : X, {σ : Gal(L/k) | σ • x = x} ∈ 𝓝 1) :
    let χ := (cyclotomicCharacter N).1.comp toConstants
    letI := geomAction (X := X) χ
    (A : DivisorDescent.CuspCoordinate k L C (geom N X)) →
      (DivisorDescent.CuspCoordinate.fixedDivisors k L (geom N X) ⧸ A.basePrincipal.range) ≃+
        A.fixedClasses := by
  let χ := (cyclotomicCharacter N).1.comp toConstants
  letI := geomAction (X := X) χ
  dsimp only
  intro A
  apply geomFixedDivisorClassEquiv A toConstants cont point
  · intro σ d x
    change d.val.1 (σ⁻¹ • σ • x) = d.val.1 x
    simp
  · intro σ d x
    change d.val.2 (cyclotomicCusp (χ σ)⁻¹ (cyclotomicCusp (χ σ) x)) = _
    simp [← cyclotomicCusp_mul]

namespace CurvePresentation

universe uPoint uF uY

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {F : Type uF} {Y : Type uY}
    [AddCommGroup F] [AddCommGroup Y] {v : F →+ Y} {expansion : F →+ Additive (Weierstrass.Frac p)ˣ}
    (C : CurvePresentation.{uPoint,uF,uY} p N v expansion)

theorem base_support :
    C.restrict.ker ≤ (openRestrict N C.Point).ker.comap (base N C.Point) := by
  intro d hd
  apply RationalDivisors.base_support
  apply C.openEquiv.injective
  exact hd.trans (map_zero C.openEquiv).symm

end CurvePresentation

end OggCES.J0.RationalDivisors
