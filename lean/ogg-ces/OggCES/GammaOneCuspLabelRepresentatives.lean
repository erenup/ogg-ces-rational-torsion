import OggCES.GammaOneRationalCuspCriterion
import OggCES.GammaOneCuspOrbitCoordinates
import OggCES.GammaOneCuspWidthFormula

/-! # Representatives and denominators of the arithmetic cusp orbits -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J0
open scoped MatrixGroups
variable {N : ℕ} [NeZero N]

/-- Bézout completion of the primitive column (x,d) of a signed label. -/
def SignedCuspLabel.matrix (l : SignedCuspLabel N) : SL(2,ℤ) :=
  ⟨!![(l.numerator:ℤ), -l.numerator.gcdB l.denominator;
      (l.denominator:ℤ), l.numerator.gcdA l.denominator],by
    have e := Nat.gcd_eq_gcd_ab l.numerator l.denominator
    rw [l.coprime.gcd_eq_one] at e
    rw [Matrix.det_fin_two]
    change (l.numerator:ℤ)*l.numerator.gcdA l.denominator -
      (-l.numerator.gcdB l.denominator)*(l.denominator:ℤ) = 1
    linear_combination -e⟩

/-- The geometric cusp attached to a primitive rational representative x/d. -/
def SignedCuspLabel.cusp (l : SignedCuspLabel N) : GeometricCusps N :=
  ⟨fourierCuspPlace N l.matrix,fourierCuspPlace_pole N _⟩

omit [NeZero N] in
theorem SignedCuspLabel.matrix_denominator (l : SignedCuspLabel N) :
    N.gcd (l.matrix 1 0).natAbs = l.denominator := by
  change N.gcd (l.denominator:ℤ).natAbs = l.denominator
  rw [Int.natAbs_natCast,Nat.gcd_eq_right l.dvd_level]

/-- Every actual cusp is a conjugate of the cusp of a signed reduced fraction. -/
theorem exists_label_conjugate (odd : Odd N) (v : GeometricCusps N) :
    ∃ l : SignedCuspLabel N, cuspConjugate N l.cusp.val v.val := by
  obtain ⟨g,eqn⟩ := exists_fourierCuspPlace N v.val v.property
  obtain ⟨l,h,u,sgn,up,lo⟩ := exists_signed_cusp_label odd g
  have src : (l.matrix 1 0 : ZMod N) = (1 : (ZMod N)ˣ).val*l.denominator := by
    change ((l.denominator:ℤ):ZMod N) = 1*l.denominator
    rw [Int.cast_natCast,one_mul]
  have top : (l.matrix 0 0 : ZMod l.denominator) = h 0 0 := by
    change ((l.numerator:ℤ):ZMod l.denominator) = h 0 0
    rw [Int.cast_natCast,up]
  obtain ⟨σ,law⟩ := reaches_cusp_of_column l.dvd_level 1 u src lo top
  have same : fourierCuspPlace N h = v.val := by
    rcases sgn with rfl|rfl
    · exact eqn
    · exact (fourierCuspPlace_neg _).trans eqn
  exact ⟨l,σ,law.trans same⟩

/-- The denominator of a signed cusp label is determined by the orbit of its geometric place. -/
theorem denominator_of_conjugate_labels (large : 5 ≤ N) (l k : SignedCuspLabel N)
    (related : cuspConjugate N l.cusp.val k.cusp.val) : l.denominator = k.denominator := by
  obtain ⟨σ,eqn⟩ := related
  have ord := SemilinearAut.ord_smul (arithmeticGalois (x1FunctionField N) σ) l.cusp.val (geometricJ N)
  rw [geometricJ_fixed N σ,eqn] at ord
  have a := fourierCusp_poleMultiplicity large l.matrix
  have b := fourierCusp_poleMultiplicity large k.matrix
  rw [l.matrix_denominator] at a
  rw [k.matrix_denominator] at b
  have e : N/l.denominator = N/k.denominator :=
    a.symm.trans ((congrArg (fun n : ℤ ↦ (-n).toNat) ord.symm).trans b)
  have dp : 0 < l.denominator := by have := l.small; omega
  have positive : 0 < N/l.denominator := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) l.dvd_level) dp
  apply Nat.eq_of_mul_eq_mul_right positive
  rw [Nat.mul_div_cancel' l.dvd_level,e,Nat.mul_div_cancel' k.dvd_level]

/-- Away from two and three, an individual cusp is rational precisely when
the denominator in its signed orbit label is the full level. -/
theorem label_fixed_iff_denominator (cop : N.Coprime 6) (l : SignedCuspLabel N) :
    (∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • l.cusp.val = l.cusp.val) ↔ l.denominator = N := by
  rw [show l.cusp.val = fourierCuspPlace N l.matrix from rfl,fourierCusp_fixed_iff_lower_zero cop]
  change ((l.denominator:ℤ):ZMod N) = 0 ↔ l.denominator = N
  rw [Int.cast_natCast,ZMod.natCast_eq_zero_iff]
  exact ⟨fun h ↦ Nat.dvd_antisymm l.dvd_level h,fun h ↦ by rw [h]⟩

end OggCES.J1.Cuspidal

