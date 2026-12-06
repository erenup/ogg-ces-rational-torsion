import OggCES.ForgetfulPullback
import OggCES.ReverseModularEquation

/-! The second degeneracy map, with pullback q ↦ qʳ on actual Fourier
functions. Both directions of the monic modular equation control regularity. -/

section
noncomputable section

set_option maxHeartbeats 1200000

namespace OggCES.J0.Degeneracy

open IsDedekindDomain Polynomial WithZero
open scoped Polynomial

attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

local instance : CharZero (LaurentSeries ℚ) :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) HahnSeries.C_injective

local instance : Algebra ℚ (LaurentSeries ℚ) := HahnSeries.powerSeriesAlgebra ℤ ℚ

def fourierEquiv {N : ℕ} (hn : N ≠ 0) : IntegralFourier.jField N ≃+* GlobalTate.field ℚ N hn :=
  RingEquiv.ofBijective (FourierDivisor.functionHom hn) ⟨(FourierDivisor.functionHom hn).injective,by
    intro x
    have hx := x.property
    change x.val ∈ (JFourier.generatedField ℚ N hn).toSubfield at hx
    rw [← JFourier.jField_image N hn] at hx
    obtain ⟨y,hy,e⟩ := hx
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩⟩

def laurent {N : ℕ} (hn : N ≠ 0) : GlobalTate.field ℚ N hn →+* LaurentSeries ℚ where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {M N r : ℕ} (hm : M ≠ 0) (hn : N ≠ 0) (hr : r ≠ 0) (h : r*M ∣ N)

local notation "Km" => GlobalTate.field ℚ M hm
local notation "Kn" => GlobalTate.field ℚ N hn
local notation "Rm" => GlobalTate.affineRing ℚ M hm
local notation "Rn" => GlobalTate.affineRing ℚ N hn

def inclusion : Km →+* Kn :=
  (fourierEquiv hn).toRingHom.comp ((IntegralFourier.degeneracy hr h).comp (fourierEquiv hm).symm.toRingHom)

theorem inclusion_function (x : IntegralFourier.jField M) :
    inclusion hm hn hr h (FourierDivisor.function hm x) =
      FourierDivisor.function hn (IntegralFourier.degeneracy hr h x) := by
  change fourierEquiv hn (IntegralFourier.degeneracy hr h ((fourierEquiv hm).symm (fourierEquiv hm x))) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem inclusion_X :
    (inclusion hm hn hr h (GlobalTate.polynomialBase ℚ M hm X)).val = GlobalTate.jN ℚ r hr := by
  have mem : IntegralFourier.j ∈ IntegralFourier.jField M := by
    simpa only [IntegralFourier.substitute_one] using IntegralFourier.jField_generator one_ne_zero (one_dvd M)
  have e : GlobalTate.polynomialBase ℚ M hm X = FourierDivisor.function hm ⟨_,mem⟩ :=
    Subtype.ext (GlobalTate.polynomialBase_X ℚ M hm)
  rw [e,inclusion_function]
  rfl

theorem coordinate_integral {K L A : Type*} [Field K] [Field L] [CommRing A]
    [Algebra ℚ[X] K] [Algebra A L] (f : K →+* L) (c : ℚ →+* A)
    (reg : IsIntegral A (f (algebraMap ℚ[X] K X))) {x : K} (hx : IsIntegral ℚ[X] x) :
    IsIntegral A (f x) := by
  let T := integralClosure A L
  let y : T := ⟨_,reg⟩
  let ev : ℚ[X] →+* T := eval₂RingHom ((algebraMap A T).comp c) y
  have square : (algebraMap T L).comp ev = f.comp (algebraMap ℚ[X] K) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp only [ev,RingHom.comp_apply,coe_eval₂RingHom,eval₂_X]
    rfl
  exact isIntegral_trans (A := T) _ (IsIntegral.map_of_comp_eq ev f square hx)

theorem new_coordinate_integral :
    IsIntegral ℚ[X] (inclusion hm hn hr h (GlobalTate.polynomialBase ℚ M hm X)) := by
  obtain ⟨Q,mon,rel⟩ := JFourier.modular_equation_over r hr
  refine ⟨Q,mon,?_⟩
  apply (show Function.Injective (laurent hn) from Subtype.val_injective)
  rw [map_zero,hom_eval₂]
  change Q.eval₂ ((laurent hn).comp (GlobalTate.polynomialBase ℚ N hn)) _ = 0
  have square : (laurent hn).comp (GlobalTate.polynomialBase ℚ N hn) =
      eval₂RingHom (Rat.castHom _) (GlobalTate.j ℚ) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp only [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X]
    exact GlobalTate.polynomialBase_X ℚ N hn
  rw [square]
  change Q.eval₂ _ (inclusion hm hn hr h (GlobalTate.polynomialBase ℚ M hm X)).val = 0
  rw [inclusion_X]
  exact rel ℚ

def affineInclusion : Rm →+* Rn :=
  (((inclusion hm hn hr h).comp (algebraMap Rm Km)).codRestrict (Rn).toSubring fun x ↦
    coordinate_integral (inclusion hm hn hr h) Polynomial.C (new_coordinate_integral hm hn hr h) x.property)

/-- The reverse modular equation makes the original j-coordinate integral
over the lower-level normalization embedded via q ↦ qʳ. -/
theorem old_coordinate_integral :
    letI := ((inclusion hm hn hr h).comp (algebraMap Rm Km)).toAlgebra
    IsIntegral Rm (GlobalTate.polynomialBase ℚ N hn X) := by
  let := ((inclusion hm hn hr h).comp (algebraMap Rm Km)).toAlgebra
  obtain ⟨Q,mon,rel⟩ := JFourier.reverse_modular_equation r hr
  let toRing := algebraMap ℚ[X] Rm
  refine ⟨Q.map toRing,mon.map _,?_⟩
  rw [eval₂_map]
  let co := laurent hn
  apply co.injective
  rw [map_zero,hom_eval₂]
  have square : co.comp ((algebraMap Rm Kn).comp toRing) =
      eval₂RingHom (HahnSeries.C : ℚ →+* LaurentSeries ℚ) (GlobalTate.jN ℚ r hr) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp only [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X]
    change (inclusion hm hn hr h (GlobalTate.polynomialBase ℚ M hm X)).val = _
    exact inclusion_X hm hn hr h
  rw [square]
  change Q.eval₂ _ (GlobalTate.polynomialBase ℚ N hn X).val = 0
  rw [GlobalTate.polynomialBase_X]
  exact rel

theorem integral_extension :
    letI := (affineInclusion hm hn hr h).toAlgebra
    Algebra.IsIntegral Rm Rn := by
  let alg : Algebra Rm Rn := (affineInclusion hm hn hr h).toAlgebra
  let _ : SMul Rm Rn := alg.toSMul
  let _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
  let := ((inclusion hm hn hr h).comp (algebraMap Rm Km)).toAlgebra
  let : IsScalarTower Rm Rn Kn := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨fun x ↦ (isIntegral_algebraMap_iff (R := Rm) (A := Rn) (B := Kn)
    (IsFractionRing.injective Rn Kn)).mp ?_⟩
  exact coordinate_integral (RingHom.id Kn) ((algebraMap ℚ[X] Rm).comp C)
    (old_coordinate_integral hm hn hr h) x.property

private theorem finite_of_integral_coordinate {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra ℚ[X] B] [Module.Finite ℚ[X] B] (constants : ℚ →+* A)
    (iy : IsIntegral A (algebraMap ℚ[X] B X)) : Module.Finite A B := by
  let y := algebraMap ℚ[X] B X
  let T := Algebra.adjoin A ({y} : Set B)
  let : Module.Finite A T := Algebra.finite_adjoin_simple_of_isIntegral iy
  let c := (algebraMap A T).comp constants
  let ev : ℚ[X] →+* T := eval₂RingHom c ⟨y,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let := ev.toAlgebra
  let : IsScalarTower ℚ[X] T B := by
    apply IsScalarTower.of_algebraMap_eq'
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change y = (algebraMap T B) (ev X)
    simp only [ev,coe_eval₂RingHom,eval₂_X]
    rfl
  let : Module.Finite T B := Module.Finite.of_restrictScalars_finite ℚ[X] T B
  exact Module.Finite.trans T B

/-- The regular pullback is finite: adjoining the original j-coordinate
to the lower ring gives a finite intermediate ring containing ℚ[j]. -/
theorem finite_extension : (affineInclusion hm hn hr h).Finite := by
  let alg : Algebra Rm Rn := (affineInclusion hm hn hr h).toAlgebra
  let _ : SMul Rm Rn := alg.toSMul
  let _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
  change Module.Finite Rm Rn
  let := ((inclusion hm hn hr h).comp (algebraMap Rm Km)).toAlgebra
  let : IsScalarTower Rm Rn Kn := IsScalarTower.of_algebraMap_eq' rfl
  apply finite_of_integral_coordinate ((algebraMap ℚ[X] Rm).comp C)
  exact (isIntegral_algebraMap_iff (R := Rm) (A := Rn) (B := Kn)
    (IsFractionRing.injective Rn Kn)).mp (old_coordinate_integral hm hn hr h)

private theorem finite_on_fractions {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field K] [Field L] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra A L] [Algebra K L]
    [IsScalarTower A K L] [IsScalarTower A B L] : Module.Finite K L :=
  Module.Finite.of_isLocalization A B (nonZeroDivisors A)

open scoped nonZeroDivisors in
theorem finite_separable :
    letI := (inclusion hm hn hr h).toAlgebra
    FiniteDimensional Km Kn ∧ Algebra.IsSeparable Km Kn := by
  let := (inclusion hm hn hr h).toAlgebra
  let alg : Algebra Rm Rn := (affineInclusion hm hn hr h).toAlgebra
  let _ : SMul Rm Rn := alg.toSMul
  let _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
  let := ((inclusion hm hn hr h).comp (algebraMap Rm Km)).toAlgebra
  let towerField : IsScalarTower Rm Km Kn := IsScalarTower.of_algebraMap_eq' rfl
  let towerRing : IsScalarTower Rm Rn Kn := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree Rm Rn := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun x y e ↦ Subtype.ext ((inclusion hm hn hr h).injective (congrArg Subtype.val e)))
  let : Module.Finite Rm Rn := finite_extension hm hn hr h
  let : Module.Finite Km Kn := @finite_on_fractions Rm Rn Km Kn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ towerField towerRing
  let : CharZero Km := charZero_of_injective_ringHom (f := GlobalTate.rationalBase ℚ M hm)
    (GlobalTate.rationalBase ℚ M hm).injective
  exact ⟨inferInstance,inferInstance⟩

/-- Contraction of a genuine affine closed point along the second degeneracy map. -/
def point (w : HeightOneSpectrum Rn) : HeightOneSpectrum Rm :=
  let := (affineInclusion hm hn hr h).toAlgebra
  let : Algebra.IsIntegral Rm Rn := integral_extension hm hn hr h
  w.under Rm

def ramification (w : HeightOneSpectrum Rn) : ℕ :=
  let := (affineInclusion hm hn hr h).toAlgebra
  (point hm hn hr h w).asIdeal.ramificationIdx' w.asIdeal

/-- The ramification index multiplies the order at the image point. -/
theorem pull_order (w : HeightOneSpectrum Rn) (x : Km) :
    -log (w.valuation Kn (inclusion hm hn hr h x)) =
      (ramification hm hn hr h w : ℤ) * -log ((point hm hn hr h w).valuation Km x) :=
  HeightOnePullback.neg_log_map (affineInclusion hm hn hr h) (inclusion hm hn hr h)
    (RingHom.ext fun _ ↦ rfl) (point hm hn hr h w) w rfl x

/-- Every fiber of the degeneracy map on the affine normalizations is finite. -/
theorem finite_fiber (v : HeightOneSpectrum Rm) : ((point hm hn hr h) ⁻¹' {v}).Finite := by
  refine IsDedekindDomain.HeightOneSpectrum.finite_fiber_of_comap (affineInclusion hm hn hr h) ?_
    (point hm hn hr h) (fun _ ↦ rfl) v
  intro a b eqn
  exact Subtype.ext ((inclusion hm hn hr h).injective (congrArg Subtype.val eqn))

/-- Pullback of open divisors, weighted by the actual integer ramification indices. -/
def pullDivisor : (HeightOneSpectrum Rm →₀ ℤ) →+ (HeightOneSpectrum Rn →₀ ℤ) :=
  Forgetful.weightedPullback (point hm hn hr h)
    (fun w ↦ (ramification hm hn hr h w : ℤ)) (finite_fiber hm hn hr h)

@[simp] theorem pullDivisor_apply (D : HeightOneSpectrum Rm →₀ ℤ) (w : HeightOneSpectrum Rn) :
    pullDivisor hm hn hr h D w = (ramification hm hn hr h w : ℤ) * D (point hm hn hr h w) :=
  HeightOnePullback.weightedPullback_apply _ _ (finite_fiber hm hn hr h) D w

/-- Principal divisors commute with q ↦ qʳ on the normalized affine charts. -/
theorem pull_principal (u : IntegralFourier.Functions M) :
    FourierDivisor.openDivisor hn
      ((Units.map (IntegralFourier.degeneracy hr h).toMonoidHom).toAdditive u) =
      pullDivisor hm hn hr h (FourierDivisor.openDivisor hm u) := by
  apply Finsupp.ext
  intro w
  simp only [pullDivisor_apply, FourierDivisor.openDivisor_apply]
  have e := pull_order hm hn hr h w (FourierDivisor.function hm u.toMul.val)
  rw [inclusion_function] at e
  exact e

/-- Compatibility with the precise bad-prime function pullback in the level induction. -/
theorem pull_principal_quotient (dvd : r ∣ N) (u : IntegralFourier.Functions (N/r)) :
    let hq : N/r ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dvd) (Nat.pos_of_ne_zero hr)).ne'
    let hd : r*(N/r) ∣ N := by rw [Nat.mul_div_cancel' dvd]
    FourierDivisor.openDivisor hn (IntegralFourier.pull N r u) =
      pullDivisor hq hn hr hd (FourierDivisor.openDivisor hq u) := by
  dsimp only
  unfold IntegralFourier.pull
  rw [dif_pos ⟨hr,dvd⟩]
  exact pull_principal _ hn hr _ u

end OggCES.J0.Degeneracy
