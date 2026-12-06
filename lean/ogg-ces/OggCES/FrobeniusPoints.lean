module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Order

/-! # Arithmetic Frobenius on rational specializations

The field Frobenius acts on scheme-valued points by precomposition. Points over
the prime field are fixed after any extension of scalars. Properness extends
p-adic generic points to integral sections before reducing them.
-/

@[expose] public section
noncomputable section
namespace OggCES.J0.LargePrime

open AlgebraicGeometry CategoryTheory

variable (r : ℕ) [Fact r.Prime]

abbrev ResidueClosure := AlgebraicClosure (ZMod r)

/-- Frobenius on the residue-field closure, as an algebra endomorphism. -/
def residueFrobenius : ResidueClosure r →ₐ[ZMod r] ResidueClosure r :=
  FiniteField.frobeniusAlgHom _ _

@[simp] theorem residueFrobenius_apply (x : ResidueClosure r) :
    residueFrobenius r x = x^r := by
  simp [residueFrobenius]

/-- For any affine scheme, applying the coordinate-wise r-th power to the
scalar extension of an Fᵣ-valued point fixes its algebra homomorphism. -/
theorem affinePoint_frobenius {A : Type*} [CommRing A] [Algebra (ZMod r) A]
    (x : A →ₐ[ZMod r] ZMod r) :
    (residueFrobenius r).comp ((Algebra.ofId (ZMod r) (ResidueClosure r)).comp x) =
      (Algebra.ofId (ZMod r) (ResidueClosure r)).comp x := by
  ext a
  exact (residueFrobenius r).commutes (x a)

/-- Extension of scalars on a prime-field point of any scheme. -/
def baseChangePoint {X : Scheme} (x : Spec (.of (ZMod r)) ⟶ X) :
    Spec (.of (ResidueClosure r)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod r) (ResidueClosure r))) ≫ x

/-- Action of Frobenius on a geometric point of any scheme, including
nonaffine schemes such as Jacobians. -/
def geomFrobenius {X : Scheme} (x : Spec (.of (ResidueClosure r)) ⟶ X) :
    Spec (.of (ResidueClosure r)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (residueFrobenius r).toRingHom) ≫ x

@[simp] theorem geomFrobenius_baseChange {X : Scheme} (x : Spec (.of (ZMod r)) ⟶ X) :
    geomFrobenius r (baseChangePoint r x) = baseChangePoint r x := by
  have h : (residueFrobenius r).toRingHom.comp (algebraMap (ZMod r) (ResidueClosure r)) =
      algebraMap (ZMod r) (ResidueClosure r) := RingHom.ext (residueFrobenius r).commutes
  rw [geomFrobenius, baseChangePoint, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

variable {G S : Type*} [AddCommGroup G] [AddCommGroup S]

/-- A faithful realization of special-fiber points. Rational specialization
is expressed by descent to the actual prime field. -/
structure SpecialFiberPoints (red : G →+ S) (F : S →+ S) where
  model : Scheme.{0}
  geometric : S → (Spec (.of (ResidueClosure r)) ⟶ model)
  faithful : Function.Injective geometric
  frobenius_on_points : ∀ s, geometric (F s) = geomFrobenius r (geometric s)
  rational : ∀ P, ∃ x : Spec (.of (ZMod r)) ⟶ model,
    geometric (red P) = baseChangePoint r x

variable {r}

theorem SpecialFiberPoints.frobenius_rational {red : G →+ S} {F : S →+ S}
    (C : SpecialFiberPoints r red F) (P : G) : F (red P) = red P := by
  obtain ⟨x,hx⟩ := C.rational P
  apply C.faithful
  rw [C.frobenius_on_points, hx, geomFrobenius_baseChange]

/-- The generic point of the unramified p-adic valuation ring. -/
def padicGeneric (r : ℕ) [Fact r.Prime] : Spec (.of ℚ_[r]) ⟶ Spec (.of ℤ_[r]) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ_[r] ℚ_[r]))

/-- Properness gives a unique integral section extending a p-adic point. -/
theorem proper_padic_extension {X : Scheme.{0}} (π : X ⟶ Spec (.of ℤ_[r])) [IsProper π]
    (x : Spec (.of ℚ_[r]) ⟶ X) (hx : x ≫ π = padicGeneric r) :
    ∃! z : Spec (.of ℤ_[r]) ⟶ X, padicGeneric r ≫ z = x ∧ z ≫ π = 𝟙 _ := by
  let sq : ValuativeCommSq π := {
    R := ℤ_[r]
    K := ℚ_[r]
    i₁ := x
    i₂ := 𝟙 _
    commSq := ⟨by simpa [padicGeneric] using hx⟩ }
  have hp : IsProper π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  let u := (hp.1.1.1 sq).some
  refine ⟨u.default.l, ⟨u.default.fac_left,u.default.fac_right⟩, ?_⟩
  rintro z ⟨hz,hr⟩
  let w : sq.commSq.LiftStruct := ⟨z,hz,hr⟩
  exact congrArg CommSq.LiftStruct.l (u.uniq w)

/-- Specialization from a proper integral model. The comparison asks that
the reduction map sends a section to its geometric special fiber, and
properness supplies the section itself. -/
def SpecialFiberPoints.ofProperModel {red : G →+ S} {F : S →+ S}
    (X : Scheme.{0}) (π : X ⟶ Spec (.of ℤ_[r])) [IsProper π]
    (geometric : S → (Spec (.of (ResidueClosure r)) ⟶ X)) (faithful : Function.Injective geometric)
    (hF : ∀ s, geometric (F s) = geomFrobenius r (geometric s))
    (generic : G → (Spec (.of ℚ_[r]) ⟶ X)) (generic_over : ∀ P, generic P ≫ π = padicGeneric r)
    (reduction_of_section : ∀ P (z : Spec (.of ℤ_[r]) ⟶ X),
      padicGeneric r ≫ z = generic P → z ≫ π = 𝟙 _ →
      geometric (red P) = Spec.map (CommRingCat.ofHom
        ((algebraMap (ZMod r) (ResidueClosure r)).comp PadicInt.toZMod)) ≫ z) :
    SpecialFiberPoints r red F where
  model := X
  geometric := geometric
  faithful := faithful
  frobenius_on_points := hF
  rational P := by
    obtain ⟨z,hz,_⟩ := proper_padic_extension π (generic P) (generic_over P)
    refine ⟨Spec.map (CommRingCat.ofHom PadicInt.toZMod) ≫ z, ?_⟩
    rw [reduction_of_section P z hz.1 hz.2, baseChangePoint, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc]

/-- Over the algebraic closure the Frobenius action permutes geometric points. -/
def geomFrobeniusEquiv (r : ℕ) [Fact r.Prime] (X : Scheme.{0}) :
    (Spec (.of (ResidueClosure r)) ⟶ X) ≃ (Spec (.of (ResidueClosure r)) ⟶ X) := by
  let e := FiniteField.frobeniusAlgEquiv (ZMod r) (ResidueClosure r) r
  let j := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  refine ⟨geomFrobenius r, (j ≫ ·), ?_, ?_⟩
  · intro x
    have h : e.symm.toRingHom.comp (residueFrobenius r).toRingHom = RingHom.id _ :=
      RingHom.ext e.symm_apply_apply
    simp only [j, geomFrobenius, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  · intro x
    have h : (residueFrobenius r).toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext e.apply_symm_apply
    simp only [j, geomFrobenius, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

@[simp] theorem geomFrobeniusEquiv_apply (X : Scheme.{0}) (x : Spec (.of (ResidueClosure r)) ⟶ X) :
    geomFrobeniusEquiv r X x = geomFrobenius r x := rfl

@[simp] theorem geomFrobeniusEquiv_symm_origin (X : Scheme.{0}) (O : Spec (.of (ZMod r)) ⟶ X) :
    (geomFrobeniusEquiv r X).symm (baseChangePoint r O) = baseChangePoint r O :=
  (geomFrobeniusEquiv r X).symm_apply_eq.mpr (geomFrobenius_baseChange r O).symm

/-- Degree of a finitely supported divisor on geometric points. -/
def geometricDegree (U : Type*) : (U →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id _

@[simp] theorem geometricDegree_single {U : Type*} (x : U) (c : ℤ) :
    geometricDegree U (Finsupp.single x c) = c := Finsupp.liftAddHom_apply_single .. 

/-- Subtract deg(D)[O] to obtain the degree-zero divisor associated to D. -/
def basedDivisor {U : Type*} (O : U) : (U →₀ ℤ) →+ (geometricDegree U).ker :=
  (AddMonoidHom.id _ - (Finsupp.singleAddHom O).comp (geometricDegree U)).codRestrict _
    (fun d ↦ by simp [AddMonoidHom.mem_ker])

@[simp] theorem basedDivisor_single {U : Type*} (O x : U) :
    ((basedDivisor O (Finsupp.single x 1)) : U →₀ ℤ) =
      Finsupp.single x 1 - Finsupp.single O 1 := by simp [basedDivisor]

@[simp] theorem basedDivisor_degreeZero {U : Type*} (O : U) (D : (geometricDegree U).ker) :
    basedDivisor O D.val = D := by
  apply Subtype.ext
  change D.val - Finsupp.single O (geometricDegree _ D.val) = D.val
  rw [show geometricDegree _ D.val = 0 from D.property, Finsupp.single_zero, sub_zero]

/-- A local equation of the graph pullback of a uniformizer, up to a unit,
has exact multiplicity r in the completed one-dimensional local ring. -/
theorem frobenius_parameter_order {τ b : PowerSeries (ResidueClosure r)}
    (hτ : τ.order = 1) (u : (PowerSeries (ResidueClosure r))ˣ)
    (hb : b = u.val * τ^r) : b.order.toNat = r := by
  have hunit : u.val.order = 0 := by
    have h := PowerSeries.order_mul (u : PowerSeries (ResidueClosure r)) (u⁻¹ : (PowerSeries (ResidueClosure r))ˣ).val
    have prod : u.val * (u⁻¹).val = 1 := u.val_inv
    rw [prod, PowerSeries.order_one] at h
    exact (add_eq_zero.mp h.symm).1
  rw [hb, PowerSeries.order_mul, hunit, zero_add,
    PowerSeries.order_pow, hτ]
  simp

/-- Geometric graph description on the special curve. The point generator is
the divisor [x]−[O] for a prime-field point O. The transpose graph is weighted
by the order of its local equation at the unique inverse Frobenius point. -/
structure FrobeniusDivisorGraphs (r : ℕ) [Fact r.Prime] (F V : S →+ S) where
  curve : Scheme.{0}
  origin : Spec (.of (ZMod r)) ⟶ curve
  classMap : (geometricDegree (Spec (.of (ResidueClosure r)) ⟶ curve)).ker →+ S
  onto : Function.Surjective classMap
  parameter : (Spec (.of (ResidueClosure r)) ⟶ curve) → PowerSeries (ResidueClosure r)
  parameter_order : ∀ x, (parameter x).order = 1
  pullParameter : (Spec (.of (ResidueClosure r)) ⟶ curve) → PowerSeries (ResidueClosure r)
  local_equation : ∀ x, ∃ u : (PowerSeries (ResidueClosure r))ˣ, pullParameter x = u.val * parameter x ^ r
  graph_point : ∀ x, let aj := classMap.comp (basedDivisor (baseChangePoint r origin))
    F (aj (Finsupp.single x 1)) = aj (Finsupp.single (geomFrobenius r x) 1)
  transpose_point : ∀ x, let aj := classMap.comp (basedDivisor (baseChangePoint r origin))
    V (aj (Finsupp.single x 1)) = (pullParameter x).order.toNat •
        aj (Finsupp.single ((geomFrobeniusEquiv r curve).symm x) 1)

abbrev FrobeniusDivisorGraphs.DivZero {F V : S →+ S} (C : FrobeniusDivisorGraphs r F V) :=
  (geometricDegree (Spec (.of (ResidueClosure r)) ⟶ C.curve)).ker

/-- The sum of the two graph actions on geometric divisors of the special fiber. -/
def FrobeniusDivisorGraphs.graphSum {F V : S →+ S} (C : FrobeniusDivisorGraphs r F V) :
    ((Spec (.of (ResidueClosure r)) ⟶ C.curve) →₀ ℤ) →+
      ((Spec (.of (ResidueClosure r)) ⟶ C.curve) →₀ ℤ) :=
  let e := geomFrobeniusEquiv r C.curve
  (Finsupp.domCongr e).toAddMonoidHom + r • (Finsupp.domCongr e.symm).toAddMonoidHom

/-- The graph of Frobenius pushes each geometric point forward with
multiplicity one. This determines its effect on every divisor class. -/
theorem FrobeniusDivisorGraphs.graph_divisor {F V : S →+ S}
    (C : FrobeniusDivisorGraphs r F V)
    (D : (Spec (.of (ResidueClosure r)) ⟶ C.curve) →₀ ℤ) :
    let aj := C.classMap.comp (basedDivisor (baseChangePoint r C.origin))
    F (aj D) = aj ((Finsupp.domCongr (geomFrobeniusEquiv r C.curve)) D) := by
  let aj := C.classMap.comp (basedDivisor (baseChangePoint r C.origin))
  let push := (Finsupp.domCongr (M := ℤ) (geomFrobeniusEquiv r C.curve)).toAddMonoidHom
  have one (x) : F (aj (Finsupp.single x 1)) = aj (push (Finsupp.single x 1)) := by
    rw [C.graph_point]
    exact congrArg aj (Finsupp.equivMapDomain_single (geomFrobeniusEquiv r C.curve) x (1 : ℤ)).symm
  have allDiv : F.comp aj = aj.comp push := by
    apply Finsupp.addHom_ext
    intro x n
    change F (aj (Finsupp.single x n)) = aj (push (Finsupp.single x n))
    simpa only [← map_zsmul, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]
      using congrArg (n • ·) (one x)
  exact DFunLike.congr_fun allDiv D

/-- On every finitely supported divisor, after subtracting its degree at O,
the transpose graph acts by r times transport along inverse Frobenius. -/
theorem FrobeniusDivisorGraphs.transpose_divisor {F V : S →+ S}
    (C : FrobeniusDivisorGraphs r F V)
    (D : (Spec (.of (ResidueClosure r)) ⟶ C.curve) →₀ ℤ) :
    let aj := C.classMap.comp (basedDivisor (baseChangePoint r C.origin))
    V (aj D) = r • aj ((Finsupp.domCongr (geomFrobeniusEquiv r C.curve).symm) D) := by
  let e := (geomFrobeniusEquiv r C.curve).symm
  let aj := C.classMap.comp (basedDivisor (baseChangePoint r C.origin))
  let back := (Finsupp.domCongr (M := ℤ) e).toAddMonoidHom
  have one (x) : V (aj (Finsupp.single x 1)) = r • aj (back (Finsupp.single x 1)) := by
    rw [C.transpose_point]
    obtain ⟨u,hu⟩ := C.local_equation x
    rw [frobenius_parameter_order (C.parameter_order _) u hu]
    exact congrArg (fun d ↦ r • aj d) (Finsupp.equivMapDomain_single e x (1 : ℤ)).symm
  have allDiv : V.comp aj = r • (aj.comp back) := by
    apply Finsupp.addHom_ext
    intro x n
    change V (aj (Finsupp.single x n)) = r • aj (back (Finsupp.single x n))
    simpa only [← map_zsmul, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one, smul_comm n r]
      using congrArg (n • ·) (one x)
  exact DFunLike.congr_fun allDiv D

/-- Specialization as a sum of the two graphs at the cycle level gives the
Eichler–Shimura equality after passing to degree-zero divisor classes. -/
theorem FrobeniusDivisorGraphs.class_of_graphSum {F V : S →+ S}
    (C : FrobeniusDivisorGraphs r F V) (D D' : C.DivZero) (h : D'.val = C.graphSum D.val) :
    C.classMap D' = F (C.classMap D) + V (C.classMap D) := by
  let aj := C.classMap.comp (basedDivisor (baseChangePoint r C.origin))
  have ha : ∀ z : C.DivZero, aj z.val = C.classMap z :=
    fun z ↦ by simp [aj]
  rw [← ha D', ← ha D]
  change aj D'.val = _
  rw [C.graph_divisor D.val, C.transpose_divisor D.val, h]
  change aj (_ + r • _) = _
  rw [map_add, map_nsmul]
  rfl

theorem FrobeniusDivisorGraphs.verschiebung_frobenius {F V : S →+ S}
    (C : FrobeniusDivisorGraphs r F V) (s : S) : V (F s) = r • s := by
  let O := baseChangePoint r C.origin
  let aj := C.classMap.comp (basedDivisor O)
  have generators (x) : V (F (aj (Finsupp.single x 1))) = r • aj (Finsupp.single x 1) := by
    rw [C.graph_point x, C.transpose_point]
    obtain ⟨u,hu⟩ := C.local_equation (geomFrobenius r x)
    rw [frobenius_parameter_order (C.parameter_order _) u hu]
    rw [show (geomFrobeniusEquiv r C.curve).symm (geomFrobenius r x) = x from
      (geomFrobeniusEquiv r C.curve).symm_apply_apply x]
  have whole : (V.comp F).comp aj = r • aj := by
    apply Finsupp.addHom_ext
    intro x n
    change V (F (aj (Finsupp.single x n))) = r • aj (Finsupp.single x n)
    have h := congrArg (n • ·) (generators x)
    simpa only [← map_zsmul, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one, smul_comm n r] using h
  obtain ⟨d, rfl⟩ := C.onto s
  simpa only [AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply, aj, basedDivisor_degreeZero] using
    DFunLike.congr_fun whole d.val

end OggCES.J0.LargePrime
