module

public import OggCES.GlobalTateCenter
public import OggCES.RationalOrderTransfer
public import OggCES.FourierGalois
public import OggCES.JFieldIdentification
public import OggCES.LocalDivisorBounds

/-! Orders on the rational affine normalization give all punctured Tate-disk
orders of the arithmetic Fourier function, simultaneously for every prime. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.FourierDivisor

open Filter WithZero IsDedekindDomain
open scoped Polynomial RatFunc Topology

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- Realize the inductive Fourier function in the rational j-coordinate field. -/
def function {N : ℕ} (hN : N ≠ 0) (x : IntegralFourier.jField N) : GlobalTate.field ℚ N hN :=
  ⟨JFourier.asLaurent ℚ x.val,JFourier.jField_mem_after_baseChange ℚ N hN x⟩

/-- Divisibility at all closed points of the rational affine normalization. -/
def OrdersDivisible {N : ℕ} (hN : N ≠ 0) (x : IntegralFourier.jField N) (n : ℕ) : Prop :=
  ∀ v : HeightOneSpectrum (GlobalTate.affineRing ℚ N hN),
    (n : ℤ) ∣ -log (v.valuation (GlobalTate.field ℚ N hN) (function hN x))

/-- Valuations of a nonzero rational function on a Dedekind chart
are nontrivial at only finitely many height-one primes. -/
theorem finite_nonzero_orders (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x : K) (nx : x ≠ 0) :
    (Function.support fun v : HeightOneSpectrum R ↦ -log (v.valuation K x)).Finite := by
  classical
  have fin (a : R) (na : a ≠ 0) :
      {v : HeightOneSpectrum R | v.valuation K (algebraMap R K a) ≠ 1}.Finite := by
    apply (Ideal.finite_factors (I := Ideal.span {a}) (by simpa [Ideal.span_singleton_eq_bot] using na)).subset
    intro v hv
    exact (v.valuation_lt_one_iff_dvd (K := K) a).mp (lt_of_le_of_ne (v.valuation_le_one (K := K) a) hv)
  obtain ⟨a,b,nb,e⟩ := IsFractionRing.div_surjective R x
  have na : a ≠ 0 := fun z ↦ nx (by simpa [z] using e.symm)
  apply ((fin a na).union (fin b (mem_nonZeroDivisors_iff_ne_zero.mp nb))).subset
  intro v hv
  by_contra h
  obtain ⟨ha,hb⟩ : v.valuation K (algebraMap R K a) = 1 ∧ v.valuation K (algebraMap R K b) = 1 := by
    simpa [Set.mem_union] using h
  apply hv
  simp only [← e,map_div₀,ha,hb,div_one,log_one,neg_zero]

def functionHom {N : ℕ} (hN : N ≠ 0) : IntegralFourier.jField N →+* GlobalTate.field ℚ N hN :=
  ((JFourier.asLaurent ℚ).comp (IntegralFourier.jField N).subtype).codRestrict _
    (JFourier.jField_mem_after_baseChange ℚ N hN)

def divisorValue {N : ℕ} (hN : N ≠ 0) (u : IntegralFourier.Functions N) :
    HeightOneSpectrum (GlobalTate.affineRing ℚ N hN) →₀ ℤ :=
  let K := GlobalTate.field ℚ N hN
  let x := functionHom hN u.toMul.val
  let nx := (map_ne_zero (functionHom hN)).mpr u.toMul.ne_zero
  Finsupp.ofSupportFinite (fun v ↦ -log (v.valuation K x))
    (finite_nonzero_orders (GlobalTate.affineRing ℚ N hN) K x nx)

/-- The principal open divisor of a genuine inductive Fourier function,
on the rational normalized affine j-line. -/
def openDivisor {N : ℕ} (hN : N ≠ 0) : IntegralFourier.Functions N →+
    (HeightOneSpectrum (GlobalTate.affineRing ℚ N hN) →₀ ℤ) where
  toFun := divisorValue hN
  map_zero' := by
    ext v
    change -log (v.valuation _ (functionHom hN 1)) = 0
    simp
  map_add' u w := by
    ext v
    let K := GlobalTate.field ℚ N hN
    change -log (v.valuation K (functionHom hN (u.toMul.val * w.toMul.val))) =
      -log (v.valuation K (functionHom hN u.toMul.val)) + -log (v.valuation K (functionHom hN w.toMul.val))
    rw [map_mul,map_mul,log_mul ((map_ne_zero _).mpr ((map_ne_zero _).mpr u.toMul.ne_zero))
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr w.toMul.ne_zero)),neg_add]

@[simp] theorem openDivisor_apply {N : ℕ} (hN : N ≠ 0) (u : IntegralFourier.Functions N)
    (v : HeightOneSpectrum (GlobalTate.affineRing ℚ N hN)) :
    openDivisor hN u v = -log (v.valuation (GlobalTate.field ℚ N hN) (function hN u.toMul.val)) := rfl

/-- The pointwise order condition is exactly divisibility of the actual
finitely supported principal divisor in the additive divisor group. -/
theorem openDivisor_multiple_iff {N : ℕ} (hN : N ≠ 0) (u : IntegralFourier.Functions N) (n : ℕ) :
    (∃ D, openDivisor hN u = n • D) ↔ OrdersDivisible hN u.toMul.val n := by
  constructor
  · rintro ⟨D,hD⟩ v
    refine ⟨D v,?_⟩
    rw [← openDivisor_apply,hD,Finsupp.smul_apply,nsmul_eq_mul]
  · intro h
    let D := openDivisor hN u
    refine ⟨D.mapRange (fun a ↦ a / (n:ℤ)) (Int.zero_ediv _),?_⟩
    ext v
    change D v = (n : ℤ) * (D v / (n:ℤ))
    rw [mul_comm]
    exact (Int.ediv_mul_cancel (show (n : ℤ) ∣ D v from h v)).symm

section Evaluation

variable (p : ℕ) [Fact p.Prime] (L : Type*) [NontriviallyNormedField L] [CompleteSpace L]
  [NormedAlgebra ℚ_[p] L] [CharZero L]

/-- Embed the rational field into germs after coefficientwise scalar extension. -/
def rationalGerm {N : ℕ} (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    GlobalTate.field ℚ N hN →+* DiscCenter.germs β :=
  (LevelBaseChange.realization p L N hN β hb).toRingHom.comp (FourierGalois.rationalInclusion L N hN)

theorem rationalGerm_function {N : ℕ} (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) (x : IntegralFourier.jField N) :
    rationalGerm p L hN β hb (function hN x) = PadicDisc.integralGerm p L β hb x.val := by
  let hx := JFourier.jField_mem_after_baseChange L N hN x
  have eqn : FourierGalois.rationalInclusion L N hN (function hN x) =
      ⟨JFourier.asLaurent L x.val,hx⟩ := Subtype.ext (FourierBaseChange.coefficients_asLaurent L x.val)
  change LevelBaseChange.realization p L N hN β hb (FourierGalois.rationalInclusion L N hN (function hN x)) = _
  rw [eqn, LevelBaseChange.realization_fraction]

theorem rationalGerm_X {N : ℕ} (hN : N ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    (rationalGerm p L hN β hb (GlobalTate.rationalBase ℚ N hN RatFunc.X)).val =
      ((TateJ.j : L → L) : Germ (𝓝[≠] β) L) := by
  have hQ : (GlobalTate.rationalBase ℚ N hN RatFunc.X).val = GlobalTate.j ℚ := by
    simpa [GlobalTate.polynomialBase] using GlobalTate.polynomialBase_X ℚ N hN
  have h : FourierGalois.rationalInclusion L N hN (GlobalTate.rationalBase ℚ N hN RatFunc.X) =
      ⟨GlobalTate.j L,IntermediateField.subset_adjoin _ _ (by simp)⟩ := by
    apply Subtype.ext
    change FourierBaseChange.coefficients L (GlobalTate.rationalBase ℚ N hN RatFunc.X).val = GlobalTate.j L
    rw [hQ]
    exact FourierBaseChange.coefficients_asLaurent L _
  change (LevelBaseChange.realization p L N hN β hb (FourierGalois.rationalInclusion L N hN _)).val = _
  rw [h,LevelBaseChange.realization_j,PadicDisc.integralGerm_j]

/-- No identification of the disk parameter with an algebraic point over ℚ is
needed. The ramification index in the restriction of a valuation preserves
divisibility. -/
theorem integral_germ_order_dvd {N : ℕ} (hN : N ≠ 0) (x : IntegralFourier.jField N) (n : ℕ)
    (divisor : OrdersDivisible hN x n) (β : L) (nb : β ≠ 0) (hb : ‖β‖ < 1) :
    (n : ℤ) ∣ -log (DiscCenter.germValuation β (PadicDisc.integralGerm p L β hb x.val)) := by
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  rw [← rationalGerm_function p L hN β hb x]
  exact DiscCenter.rational_divisor_dvd_tate_order _ nb hb (rationalGerm p L hN β hb)
    (rationalGerm_X p L hN β hb) _ n divisor

end Evaluation

/-- For every prime the reduced distinguished numerator and denominator of
the nonzero Fourier fraction are nth powers if its rational open divisor
is divisible by n. -/
theorem radical_pair_at_prime {N n : ℕ} (hN : N ≠ 0) (hn : 0 < n) (x : IntegralFourier.jField N)
    (nx : x.val ≠ 0) (divisor : OrdersDivisible hN x n) (p : ℕ) [Fact p.Prime] :
    Nonempty (PadicDisc.RadicalPair (PadicDisc.fractionReduction (PadicDisc.fourierUnit p x nx)) n) := by
  apply PadicDisc.exists_radical_pair _ hn
  exact integral_germ_order_dvd p ℂ_[p] hN x n divisor

end OggCES.J0.FourierDivisor
