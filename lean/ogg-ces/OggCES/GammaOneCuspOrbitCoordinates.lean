import OggCES.GammaOneCuspPoleWidth
import OggCES.GammaOneYangCuspidalQuotients
import OggCES.GammaOneRationalCuspDifferences

/-! # Integral coordinates on nonrational Galois cusp orbits -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve
open scoped Classical
variable {N : ℕ} [NeZero N]
local notation "G" => arithmeticGalois (x1FunctionField N)
local notation "D" => Divisor (AlgebraicClosure ℚ) (x1FunctionFieldBar N)

/-- Two geometric places in the same arithmetic Galois orbit. -/
def cuspConjugate (N : ℕ) (v w : GeometricPlace N) : Prop :=
  ∃ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • v = w

omit [NeZero N] in
theorem cuspConjugate_refl (v : GeometricPlace N) : cuspConjugate N v v := ⟨1,by rw [map_one,one_smul]⟩

omit [NeZero N] in
theorem cuspConjugate_smul (v w : GeometricPlace N) (σ : GaloisGroup) :
    cuspConjugate N v (G σ • w) ↔ cuspConjugate N v w := by
  constructor
  · rintro ⟨τ,eqn⟩
    exact ⟨σ⁻¹*τ,by rw [map_mul,map_inv,mul_smul,eqn,inv_smul_smul]⟩
  · rintro ⟨τ,rfl⟩
    exact ⟨σ*τ,by rw [map_mul,mul_smul]⟩

omit [NeZero N] in
private theorem pole_of_conjugate (v : GeometricCusps N) {w : GeometricPlace N} (h : cuspConjugate N v.val w) :
    w.ord (geometricJ N) < 0 := by
  obtain ⟨σ,rfl⟩ := h
  have z := SemilinearAut.ord_smul (G σ) v.val (geometricJ N)
  rw [geometricJ_fixed N σ] at z
  exact z.trans_lt v.property

private def orbitCycle (v : GeometricCusps N) : D := by
  classical
  let := geometricCusps_finite N
  let := Fintype.ofFinite (GeometricCusps N)
  let s := (Finset.univ : Finset (GeometricCusps N)).image Subtype.val
  exact Finsupp.onFinset s (fun w ↦ if cuspConjugate N v.val w then 1 else 0) (by
    intro w nz
    by_contra miss
    have hc : ¬cuspConjugate N v.val w := fun h ↦ miss
      (Finset.mem_image.mpr ⟨⟨w,pole_of_conjugate v h⟩,Finset.mem_univ _,rfl⟩)
    simp [hc] at nz)

private theorem orbitCycle_order (v : GeometricCusps N) (w : GeometricPlace N) :
    (orbitCycle v) w = (if cuspConjugate N v.val w then 1 else 0) := rfl

/-- The orbit sum, corrected to degree zero at the rational cusp at infinity. -/
def markedCuspOrbit (v : GeometricCusps N) : invariantPoleDivisors N := by
  classical
  let A := orbitCycle v
  let B : GeometricDegreeZero N := ⟨A - Finsupp.single (infinityPlace N) A.degree,by
    rw [Divisor.mem_degZero,map_sub,Divisor.degree_single,geometric_place_degree,Nat.cast_one,mul_one,sub_self]⟩
  refine ⟨B,?_,?_⟩
  · intro w hw
    have ne : infinityPlace N ≠ w := fun h ↦ hw.not_gt (h ▸ infinity_pole N)
    have miss : ¬ cuspConjugate N v.val w := fun h ↦ hw.not_gt (pole_of_conjugate v h)
    change (A - Finsupp.single (infinityPlace N) A.degree) w = 0
    rw [Finsupp.sub_apply,show A w = _ from orbitCycle_order v w,if_neg miss,Finsupp.single_eq_of_ne ne.symm,sub_zero]
  · intro σ
    have stable : G σ • A = A := by
      ext w
      rw [SemilinearAut.divisor_smul_apply]
      change (orbitCycle v) ((G σ)⁻¹ • w) = (orbitCycle v) w
      rw [← map_inv,orbitCycle_order,orbitCycle_order]
      simp only [cuspConjugate_smul]
    change G σ • (A - Finsupp.single (infinityPlace N) A.degree) = _
    rw [smul_sub,stable,SemilinearAut.smul_single,infinity_fixed]

theorem markedCuspOrbit_order (v : GeometricCusps N) (w : GeometricPlace N) (ne : w ≠ infinityPlace N) :
    (markedCuspOrbit v).val.val w = (if cuspConjugate N v.val w then 1 else 0) := by
  classical
  change (orbitCycle v - Finsupp.single (infinityPlace N) (orbitCycle v).degree) w = _
  rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne ne,sub_zero,orbitCycle_order]

/-- Read the integer coefficients of an invariant cusp divisor at chosen geometric cusps. -/
def cuspOrbitProjection {ι : Type*} (rep : ι → GeometricCusps N) : invariantPoleDivisors N →+ (ι → ℤ) where
  toFun B i := B.val.val (rep i).val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Every tuple of integer orbit coefficients occurs. The degree correction only
affects infinity, which is outside each of the chosen orbits. -/
theorem cuspOrbitProjection_surjective {ι : Type*} [Fintype ι] (rep : ι → GeometricCusps N)
    (away : ∀ i, (rep i).val ≠ infinityPlace N)
    (distinct : ∀ i j, cuspConjugate N (rep i).val (rep j).val → i=j) :
    Function.Surjective (cuspOrbitProjection rep) := by
  classical
  intro v
  refine ⟨∑ i : ι, v i • markedCuspOrbit (rep i),?_⟩
  funext j
  rw [map_sum,Finset.sum_apply]
  simp only [map_zsmul,Pi.smul_apply,zsmul_eq_mul,Int.cast_id]
  have coeff (i : ι) : cuspOrbitProjection rep (markedCuspOrbit (rep i)) j =
      if cuspConjugate N (rep i).val (rep j).val then 1 else 0 := markedCuspOrbit_order _ _ (away j)
  simp only [coeff]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ ne ↦ by rw [if_neg (fun h ↦ ne (distinct i j h)),mul_zero]),
    if_pos (cuspConjugate_refl _),mul_one]

end OggCES.J1.Cuspidal

