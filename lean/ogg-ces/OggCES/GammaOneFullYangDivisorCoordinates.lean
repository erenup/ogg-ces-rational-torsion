import OggCES.GammaOneYangOrbitLabels

/-! # The full rational cuspidal group in signed orbit coordinates -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.Yang
open scoped MatrixGroups
variable {N : ℕ} [NeZero N]

/-- The unique signed label for the cusp at infinity. -/
def infinityLabel (large : 5 ≤ N) : SignedCuspLabel N := ⟨N,dvd_rfl,1,by omega,by simp⟩

theorem infinityLabel_cusp (large : 5 ≤ N) : (infinityLabel large).cusp.val = infinityPlace N := by
  rw [← fourierCuspPlace_one N]
  apply fourierCuspPlace_of_column
  · change ((1:ℤ):ZMod N) = (((1:SL(2,ℤ)) 0 0:ℤ):ZMod N)
    simp
  · change ((N:ℤ):ZMod N) = (((1:SL(2,ℤ)) 1 0:ℤ):ZMod N)
    simp

/-- Keep one coefficient per orbit except the degree-one orbit at infinity. -/
abbrev OtherCuspLabel (large : 5 ≤ N) := {l : SignedCuspLabel N // l ≠ infinityLabel large}

private def allOrbitCoordinates (large : 5 ≤ N) : invariantPoleDivisors N →+ (OtherCuspLabel large → ℤ) :=
  cuspOrbitProjection (fun i ↦ i.val.cusp)

private theorem full_coordinates_bijective (large : 5 ≤ N) (odd : Odd N) :
    Function.Bijective (allOrbitCoordinates large) := by
  classical
  let : Finite (SignedCuspLabel N) := Finite.of_injective SignedCuspLabel.index SignedCuspLabel.index_injective
  let := Fintype.ofFinite (OtherCuspLabel large)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro D zero
    let A := D.val.val
    have off (v : GeometricPlace N) (ne : v ≠ infinityPlace N) : A v = 0 := by
      by_contra nz
      have pole : v.ord (geometricJ N) < 0 := by
        by_contra! reg
        exact nz (D.property.1 v reg)
      obtain ⟨l,σ,e⟩ := exists_label_conjugate odd ⟨v,pole⟩
      have notInf : l ≠ infinityLabel large := by
        rintro rfl
        rw [infinityLabel_cusp,infinity_fixed] at e
        exact ne e.symm
      have ord := SemilinearAut.divisor_smul_apply_smul (arithmeticGalois (x1FunctionField N) σ) A l.cusp.val
      rw [show arithmeticGalois (x1FunctionField N) σ • A = A from D.property.2 σ,e] at ord
      exact nz (ord.trans (congrFun zero ⟨l,notInf⟩))
    have shape : A = Finsupp.single (infinityPlace N) (A (infinityPlace N)) := by
      ext v
      by_cases e : v = infinityPlace N
      · subst v
        rw [Finsupp.single_eq_same]
      · rw [off _ e,Finsupp.single_eq_of_ne e]
    have degree : A.degree = 0 := D.val.property
    rw [shape,Divisor.degree_single,geometric_place_degree,Nat.cast_one,mul_one] at degree
    apply Subtype.ext
    apply Subtype.ext
    change A = 0
    rw [shape,degree,Finsupp.single_zero]
  · apply cuspOrbitProjection_surjective
    · intro i e
      apply i.property
      apply eq_label_of_conjugate large odd
      exact ⟨1,by rw [map_one,one_smul,e,infinityLabel_cusp]⟩
    · exact fun i j h ↦ Subtype.ext (eq_label_of_conjugate large odd _ _ h)

/-- The rows are the full divisors of Yang units, with the redundant
degree-one column removed. -/
def fullYangOrders (large : 5 ≤ N) (odd : Odd N) : exponentLattice N →+ (OtherCuspLabel large → ℤ) :=
  (allOrbitCoordinates large).comp (yangDivisor odd)

theorem fullYangOrders_entry (large : 5 ≤ N) (odd : Odd N) (m : exponentLattice N) (i : OtherCuspLabel large) :
    12*(i.val.denominator:ℤ)*fullYangOrders large odd m i =
      cuspNumerator N i.val.denominator i.val.numerator m.val := label_yangDivisor_order large odd i.val m

/-- The complete rational cuspidal divisor class group is the cokernel of the
explicit full Bernoulli divisor matrix. -/
def fullYangCuspidalEquiv (large : 5 ≤ N) (odd : Odd N) (cop : N.Coprime 12) :
    rationalCuspidalClasses N ≃+ (OtherCuspLabel large → ℤ) ⧸ (fullYangOrders large odd).range := by
  let E := AddEquiv.ofBijective (allOrbitCoordinates large) (full_coordinates_bijective large odd)
  exact (yangCuspidalEquiv odd cop).symm.trans (QuotientAddGroup.congr _ _ E (AddMonoidHom.map_range _ _))

end OggCES.J1.Cuspidal

