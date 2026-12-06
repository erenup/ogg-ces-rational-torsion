import OggCES.GammaOneLevelPrimeUnitPatterns
import OggCES.GammaOneGeometricDilation

/-! # A p-th root of the first powered Yang unit on X₁(p²) after dilation -/

noncomputable section
namespace OggCES.J1.Yang

open AlgebraicCurve ModularCurve UpperHalfPlane OggCES.J0 CongruenceFourier
open OggCES.J1.Cuspidal OggCES.J1.Dilation

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem label_mem (large : 5 ≤ p) : p ∈ indices (p*p) := by
  apply Finset.mem_Icc.mpr
  constructor
  · omega
  · have : 3*p ≤ p*p := Nat.mul_le_mul_right p (by omega)
    omega

private def labelExponent (p i : ℕ) : ℤ := if i=p then 12 else 0

omit [Fact p.Prime] in
private theorem label_lattice (large : 5 ≤ p) : YangLattice (p*p) (labelExponent p) := by
  have eval (w : ℕ → ℤ) : moment (p*p) w (labelExponent p) = w p * 12 := by
    simp [moment,labelExponent,mul_ite,label_mem large]
  constructor
  · change 12 ∣ moment (p*p) (fun _ => 1) (labelExponent p)
    rw [eval,one_mul]
  · change ((p*p : ℕ) : ℤ) ∣ moment (p*p) (fun i => (i : ℤ)^2) (labelExponent p)
    rw [eval,pow_two,Nat.cast_mul]
    exact dvd_mul_right _ _

/-- At level p² the exponent 12 at the single label p satisfies both of
Yang's lattice congruences. -/
def levelSquareUnit (large : 5 ≤ p) : (x1FunctionField (p*p))ˣ :=
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rationalFunction (p*p) (odd.mul odd) (labelExponent p) (label_lattice large)

/-- The powered Yang unit E₁^(12p) on X₁(p). -/
def levelOneLabelUnit (large : 5 ≤ p) : (x1FunctionField p)ˣ :=
  rationalFunction p ((Fact.out : p.Prime).odd_of_ne_two (by omega)) (singlePower p 1)
    (singlePower_lattice (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))

theorem levelSquareUnit_open (large : 5 ≤ p) (w : GeometricPlace (p*p))
    (hw : 0 ≤ w.ord (geometricJ (p*p))) :
    w.ord (rationalFunctionHom _ (levelSquareUnit large).val) = 0 := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  exact rationalFunction_open_unit (p*p) (odd.mul odd) (labelExponent p) (label_lattice large) w hw

theorem levelOneLabelUnit_open (large : 5 ≤ p) (w : GeometricPlace p)
    (hw : 0 ≤ w.ord (geometricJ p)) :
    w.ord (rationalFunctionHom _ (levelOneLabelUnit large).val) = 0 :=
  rationalFunction_open_unit _ _ _ _ w hw

theorem levelOneLabelUnit_order (large : 5 ≤ p) :
    ((infinityPlace p).ord (rationalFunctionHom _ (levelOneLabelUnit large).val) : ZMod p) = 6 := by
  have hi : 1 ∈ indices p := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  unfold levelOneLabelUnit
  rw [rationalFunction_infinityOrder,singlePower_infinityOrder hi]
  simp [bernoulliNumerator]

omit [Fact p.Prime] in
private theorem factor_scale (hp : 0<p) (z : ℍ) :
    factor (p*p) (Nat.mul_pos hp hp) p z = factor p hp 1 (dilatePoint p hp z) := by
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have atz : (dilatePoint (p*p) (Nat.mul_pos hp hp) z : ℂ) = (dilatePoint p hp (dilatePoint p hp z) : ℂ) := by
    change ((p*p : ℕ) : ℂ)*z = (p : ℂ)*((p : ℂ)*z)
    rw [Nat.cast_mul,mul_assoc]
  unfold factor
  rw [atz]
  let v : ℂ := dilatePoint p hp (dilatePoint p hp z)
  change -siegelFun (p*p) p 0 v = -siegelFun p 1 0 v
  have ratio : (p : ℂ)/((p : ℂ)*p) = 1/p := by field_simp
  have phase : 2*(Real.pi : ℂ)*Complex.I*((p : ℂ)*v)/((p : ℂ)*p) =
      2*(Real.pi : ℂ)*Complex.I*v/p := by field_simp
  simp [siegelFun,ratio,phase]

private theorem label_product (large : 5 ≤ p) (z : ℍ) :
    product (p*p) (NeZero.pos (p*p)) (labelExponent p) z =
      (factor p (NeZero.pos p) 1 (dilatePoint p (NeZero.pos p) z))^12 := by
  rw [product,Finset.prod_eq_single_of_mem p (label_mem large) (fun i _ ne => by simp [labelExponent,ne])]
  simp [labelExponent]
  rw [factor_scale (NeZero.pos p) z]

/-- Dilation of the first powered Yang unit from level p is an exact p-th
power of this rational unit at level p². -/
theorem dilation_first_unit (large : 5 ≤ p) :
    Units.map (dilationPull (Fact.out : p.Prime).pos).toMonoidHom (levelOneLabelUnit large) =
      levelSquareUnit large ^ p := by
  let hp := (Fact.out : p.Prime).pos
  have one : 1 ∈ indices p := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  apply Units.ext
  change dilationPull hp (levelOneLabelUnit large).val = (levelSquareUnit large).val^p
  apply (Fourier.towerEmbedding (p*p)).injective
  apply Subtype.ext
  rw [dilationPull_tower,map_pow]
  change towerMultiply hp (Fourier.towerEmbedding p (levelOneLabelUnit large).val).val =
    (Fourier.towerEmbedding (p*p) (levelSquareUnit large).val).val^p
  simp only [levelOneLabelUnit,levelSquareUnit,towerEmbedding_rationalFunction,towerMultiply_generator]
  let z : ℍ := ⟨Complex.I,by simp⟩
  apply (interiorGerm z).injective
  rw [map_pow,interiorGerm_generator,interiorGerm_generator]
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro v
  change (_ : TowerGenerator).f (ofComplex v) = ((_ : TowerGenerator).f (ofComplex v))^p
  rw [TowerGenerator.multiply_function]
  change product p _ (singlePower p 1) (dilatePoint p hp (ofComplex v)) =
    (product (p*p) _ (labelExponent p) (ofComplex v))^p
  rw [singlePower_product one,label_product large,← pow_mul]

end OggCES.J1.Yang

