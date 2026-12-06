import OggCES.GammaOneCuspOrbitCoordinates

/-! # Projecting the principal lattice to the nonrational cusp orbits -/

noncomputable section
namespace OggCES.J1.Cuspidal

open ModularCurve AlgebraicCurve OggCES.J1.Yang
variable {N : ℕ} [NeZero N]
local notation "G" => arithmeticGalois (x1FunctionField N)

/-- A geometric cusp moved by at least one element of the arithmetic Galois group. -/
abbrev NonrationalCusp (N : ℕ) := {v : GeometricCusps N //
  ¬ ∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • v.val = v.val}

/-- Galois orbits on the nonrational cusps. -/
def nonrationalCuspSetoid (N : ℕ) : Setoid (NonrationalCusp N) where
  r v w := cuspConjugate N v.val.val w.val.val
  iseqv := ⟨fun v ↦ cuspConjugate_refl v.val.val,by
    rintro v w ⟨σ,h⟩
    exact ⟨σ⁻¹,by rw [map_inv,← h,inv_smul_smul]⟩,by
    rintro u v w ⟨σ,h⟩ ⟨τ,j⟩
    exact ⟨τ*σ,by rw [map_mul,mul_smul,h,j]⟩⟩

abbrev NonrationalCuspOrbit (N : ℕ) := Quotient (nonrationalCuspSetoid N)

/-- A geometric representative of an orbit, used to read its coefficient. -/
def orbitRepresentative (i : NonrationalCuspOrbit N) : GeometricCusps N := i.out.val

/-- Coefficients at the nonrational cusp orbits. -/
def nonrationalOrbitProjection (N : ℕ) : invariantPoleDivisors N →+ (NonrationalCuspOrbit N → ℤ) :=
  cuspOrbitProjection orbitRepresentative

private theorem proj_onto : Function.Surjective (nonrationalOrbitProjection N) := by
  classical
  let : Finite (GeometricCusps N) := geometricCusps_finite N
  let := Fintype.ofFinite (NonrationalCuspOrbit N)
  apply cuspOrbitProjection_surjective
  · intro i h
    apply i.out.property
    change ∀ σ : GaloisGroup, G σ • (orbitRepresentative i).val = (orbitRepresentative i).val
    rw [h]
    exact infinity_fixed N
  · intro i j e
    exact Quotient.out_equiv_out.mp e

private theorem differences_le_proj_ker : differenceDivisors N ≤ (nonrationalOrbitProjection N).ker := by
  rw [differenceDivisors,AddSubgroup.closure_le]
  rintro D ⟨v,w,rfl⟩
  change nonrationalOrbitProjection N (cuspDifference N v w) = 0
  funext i
  have diff (t : RationalCusp N) : (orbitRepresentative i).val ≠ t.val := by
    intro e
    apply i.out.property
    change ∀ σ : GaloisGroup, G σ • (orbitRepresentative i).val = (orbitRepresentative i).val
    rw [e]
    exact t.property.2
  change (Finsupp.single v.val (1:ℤ) - Finsupp.single w.val 1 : GeometricPlace N →₀ ℤ) (orbitRepresentative i).val = 0
  rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne (diff v),Finsupp.single_eq_of_ne (diff w),sub_zero]

private theorem class_of_projection_zero (D : invariantPoleDivisors N) (zero : nonrationalOrbitProjection N D = 0) :
    invariantClass N D ∈ rationalCuspDifferences N := by
  apply class_mem_differences_of_rational_support
  intro v hv
  by_contra moved
  have nz := Finsupp.mem_support_iff.mp hv
  have pole : v.ord (geometricJ N) < 0 := by
    by_contra! reg
    exact nz (D.property.1 v reg)
  let point : NonrationalCusp N := ⟨⟨v,pole⟩,moved⟩
  let i : NonrationalCuspOrbit N := Quotient.mk _ point
  obtain ⟨σ,e⟩ : cuspConjugate N (orbitRepresentative i).val v := Quotient.mk_out (s:=nonrationalCuspSetoid N) point
  have val := SemilinearAut.divisor_smul_apply_smul (G σ) D.val.val (orbitRepresentative i).val
  rw [D.property.2 σ,e] at val
  exact nz (val.trans (congrFun zero i))

/-- The manuscript's projection formula: the quotient of rational cuspidal
classes by differences of rational cusps is presented by the coefficients of
principal Yang divisors on all nonrational arithmetic Galois orbits. -/
def projectedYangCuspidalEquiv (odd : Odd N) (cop : N.Coprime 12) :
    rationalCuspidalQuotient N ≃+
      (NonrationalCuspOrbit N → ℤ) ⧸ (yangDivisor odd).range.map (nonrationalOrbitProjection N) := by
  let f := nonrationalOrbitProjection N
  let P := (yangDivisor odd).range
  let H := differenceDivisors N
  let F := (QuotientAddGroup.mk' (P.map f)).comp f
  have ceil : f.ker ≤ H ⊔ P := by
    rw [show H ⊔ P = _ from (cuspDifferences_comap odd cop).symm]
    exact fun D h ↦ class_of_projection_zero D h
  have preimage : F.ker = (P.map f).comap f := by
    ext D
    change QuotientAddGroup.mk (f D) = 0 ↔ f D ∈ P.map f
    exact QuotientAddGroup.eq_zero_iff (N := P.map f) (f D)
  have ker : H ⊔ P = F.ker := by
    rw [preimage,AddSubgroup.comap_map_eq]
    exact le_antisymm (sup_le (differences_le_proj_ker.trans le_sup_right) le_sup_left) (sup_le le_sup_right ceil)
  exact (yangCuspidalQuotientEquiv odd cop).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq ker).trans (QuotientAddGroup.quotientKerEquivOfSurjective F
      ((QuotientAddGroup.mk'_surjective _).comp proj_onto)))

end OggCES.J1.Cuspidal

