import OggCES.NormalizedScalarChange
import OggCES.FourierDivisorToDisc
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.NumberTheory.RamificationInertia.Valuation

/-! Closed fibers of the change of constants on the finite-j chart.
Reduction modulo a rational closed point commutes with change of constants;
all resulting geometric fibers are reduced. -/

section
noncomputable section
namespace OggCES.J0.GeometricOpenFiber

open GlobalTate PlaneNormalization NormalizedScalarChange IsDedekindDomain
open scoped Polynomial TensorProduct
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.finiteField
  GlobalTate.scalarTower GlobalTate.separable PlaneNormalization.baseTower

variable (L : Type*) [Field L] [CharZero L] (N : ℕ) (hn : N ≠ 0)
local instance (k : Type*) [Field k] [CharZero k] : CommRing (regular k N hn) := (regular k N hn).toCommRing
local instance (k : Type*) [Field k] [CharZero k] : Algebra k (regular k N hn) := (regular k N hn).algebra
local notation "B" => (regular ℚ N hn : Type _)
local notation "BL" => (regular L N hn : Type _)

local instance (J : Ideal B) : CommRing (B ⧸ J) := Ideal.Quotient.commRing _
local instance (J : Ideal B) : Algebra ℚ (B ⧸ J) := Ideal.Quotient.algebra _
local instance (J : Ideal B) : Module ℚ (B ⧸ J) := (Ideal.Quotient.algebra ℚ).toModule
local instance (J : Ideal BL) : CommRing (BL ⧸ J) := Ideal.Quotient.commRing _
local instance (J : Ideal BL) : Algebra L (BL ⧸ J) := Ideal.Quotient.algebra _

/-- The fiber algebra itself, with the canonical coefficient-extension map. -/
def fiberEquiv (I : Ideal B) :
    (L ⊗[ℚ] (B ⧸ I)) ≃ₐ[L] (BL ⧸ I.map (regularInclusion L N hn)) := by
  let e := normalizationEquiv L N hn
  let f := (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] L ⊗[ℚ] B).toRingHom
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := ℚ) L B L I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  change I.map _ = (I.map f).map e.toRingEquiv.toRingHom
  rw [Ideal.map_map]
  apply congrArg (fun g : B →+* BL ↦ I.map g)
  apply RingHom.ext
  intro a
  change regularInclusion L N hn a = tensorInclusion L N hn (1 ⊗ₜ[ℚ] a)
  simp [tensorInclusion_pure]

private theorem finite_type : Algebra.FiniteType ℚ B := by
  let _ : Algebra ℚ[X] B := (affineRing ℚ N hn).algebra
  let _ : IsScalarTower ℚ ℚ[X] B := IsScalarTower.of_algebraMap_eq (fun c ↦ Subtype.ext (polynomialBase_C ℚ N hn c).symm)
  have _ : Module.Finite ℚ[X] B := by
    change Module.Finite ℚ[X] (affineRing ℚ N hn)
    infer_instance
  exact Algebra.FiniteType.trans (S := ℚ[X]) (R := ℚ) (A := B) inferInstance inferInstance

/-- The residue field of a rational closed point is a number field.
After arbitrary extension of constants the fiber algebra is reduced. -/
theorem reduced_fiber (v : HeightOneSpectrum B) :
    (v.asIdeal.map (regularInclusion L N hn)).IsRadical := by
  let I := v.asIdeal
  let _ : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain (affineRing ℚ N hn))
  let _ : I.IsMaximal := v.isMaximal
  let _ : Field (B ⧸ I) := Ideal.Quotient.field I
  let _ := finite_type N hn
  let _ : FiniteDimensional ℚ (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing ℚ _
  let _ : Algebra.FormallyUnramified ℚ (B ⧸ I) := Algebra.FormallyUnramified.of_isSeparable _ _
  let _ : IsReduced (L ⊗[ℚ] (B ⧸ I)) := Algebra.FormallyUnramified.isReduced_of_field L _
  rw [Ideal.isRadical_iff_quotient_reduced]
  let e := (fiberEquiv L N hn I).symm
  exact isReduced_of_injective e e.injective


/-- Over separably closed constants the geometric fiber of a rational
closed point is a finite disjoint union of rational points. -/
theorem split_fiber [IsSepClosed L] (v : HeightOneSpectrum B) :
    Algebra.IsFiniteSplit L (BL ⧸ v.asIdeal.map (regularInclusion L N hn)) := by
  let I := v.asIdeal
  let _ : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain (affineRing ℚ N hn))
  let _ : I.IsMaximal := v.isMaximal
  let _ : Field (B ⧸ I) := Ideal.Quotient.field I
  let _ := finite_type N hn
  let _ : FiniteDimensional ℚ (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing ℚ _
  let _ : Algebra.FormallyEtale ℚ (B ⧸ I) := Algebra.FormallyEtale.of_isSeparable _ _
  apply Algebra.IsFiniteSplit.of_algEquiv (fiberEquiv L N hn I)

/-- Extension of a nonzero radical ideal in a Dedekind ring has no repeated
prime factor whenever the extended ideal is radical and nonzero. -/
private theorem squarefree_of_radical {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} (red : I.IsRadical) (nz : I ≠ ⊥) : Squarefree I := by
  apply _root_.IsRadical.squarefree nz
  intro n J h
  apply Ideal.dvd_iff_le.mpr
  intro a ha
  exact red ⟨n,Ideal.dvd_iff_le.mp h (Ideal.pow_mem_pow ha _)⟩

local instance regularMapAlgebra : Algebra B BL := (regularInclusion L N hn).toAlgebra
local instance : Module B BL :=
  @Algebra.toModule B BL _ _ (regularMapAlgebra L N hn)
local instance : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain (affineRing ℚ N hn))
local instance : IsDedekindDomain BL := inferInstanceAs (IsDedekindDomain (affineRing L N hn))

theorem inclusion_injective : Function.Injective (regularInclusion L N hn) := fun _ _ eqn ↦
  Subtype.ext ((FourierGalois.rationalInclusion L N hn).injective (congrArg Subtype.val eqn))

local instance : Module.IsTorsionFree B BL :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (inclusion_injective L N hn)

/-- The ramification index is one above every rational closed point, for
every extension of the constants, including non-algebraic extensions. -/
theorem ramification_one (v : HeightOneSpectrum B) (w : HeightOneSpectrum BL)
    [w.asIdeal.LiesOver v.asIdeal] : v.asIdeal.ramificationIdx' w.asIdeal = 1 := by
  have nz : v.asIdeal.map (algebraMap B BL) ≠ ⊥ := by
    intro e
    have h := (Ideal.map_eq_bot_iff_le_ker (algebraMap B BL)).mp e
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective (algebraMap B BL) from inclusion_injective L N hn)] at h
    exact v.ne_bot (le_bot_iff.mp h)
  have sq := squarefree_of_radical (reduced_fiber L N hn v) nz
  apply Ideal.ramificationIdx'_spec
  · rw [pow_one,Ideal.map_le_iff_le_comap]
    exact (Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)).le
  · intro le
    apply w.isPrime.ne_top
    apply Ideal.isUnit_iff.mp
    apply sq w.asIdeal
    apply Ideal.dvd_iff_le.mpr
    change v.asIdeal.map (algebraMap B BL) ≤ w.asIdeal * w.asIdeal
    simpa only [show (1:ℕ)+1=2 from rfl,pow_two] using le

local notation "K" => field ℚ N hn
local notation "E" => field L N hn
local instance : Algebra B K := (affineRing ℚ N hn).toSubring.subtype.toAlgebra
local instance : Algebra BL E := (affineRing L N hn).toSubring.subtype.toAlgebra
local instance : IsFractionRing B K := inferInstanceAs (IsFractionRing (affineRing ℚ N hn) K)
local instance : IsFractionRing BL E := inferInstanceAs (IsFractionRing (affineRing L N hn) E)

/-- Restricting the normalized valuation of a geometric closed point
over a rational closed point preserves the exact valuation of every
rational function, including at closed points outside the Tate disc. -/
theorem valuation_after_baseChange (v : HeightOneSpectrum B) (w : HeightOneSpectrum BL)
    [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    w.valuation E (FourierGalois.rationalInclusion L N hn x) = v.valuation K x := by
  have reg (a : B) : w.valuation E (FourierGalois.rationalInclusion L N hn (algebraMap B K a)) =
      v.valuation K (algebraMap B K a) := by
    have eqn := v.intValuation_liesOver w a
    rw [ramification_one L N hn v w, pow_one] at eqn
    change w.valuation E (algebraMap BL E (algebraMap B BL a)) = v.valuation K (algebraMap B K a)
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    exact eqn.symm
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := B) x
  simp only [map_div₀,reg]

/-- Over algebraic constants every geometric closed point lies over a
rational closed point. The extension of constant fields may be infinite. -/
theorem integral_over_rational [Algebra.IsIntegral ℚ L] : Algebra.IsIntegral B BL := by
  constructor
  intro y
  obtain ⟨t,rfl⟩ := (tensor_bijective L N hn).surjective y
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (isIntegral_zero : IsIntegral B (0 : BL))
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | tmul c a =>
    rw [tensorInclusion_pure,Algebra.smul_def]
    have ic := IsIntegral.map_of_comp_eq (algebraMap ℚ B) (algebraMap L BL) (Subsingleton.elim _ _)
      (Algebra.IsIntegral.isIntegral (R := ℚ) c)
    exact ic.mul (show IsIntegral B (algebraMap B BL a) from isIntegral_algebraMap)

theorem geometric_valuation [Algebra.IsIntegral ℚ L] (w : HeightOneSpectrum BL) :
    ∃ v : HeightOneSpectrum B, ∀ x : K,
      w.valuation E (FourierGalois.rationalInclusion L N hn x) = v.valuation K x := by
  let _ := integral_over_rational L N hn
  let v := HeightOneSpectrum.under B w
  let _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  exact ⟨v,valuation_after_baseChange L N hn v w⟩

/-- Every rational closed point survives arbitrary extension of constants. -/
theorem exists_above (v : HeightOneSpectrum B) :
    ∃ w : HeightOneSpectrum BL, w.asIdeal.LiesOver v.asIdeal := by
  let I := v.asIdeal
  let _ : I.IsMaximal := v.isMaximal
  let _ : Field (B ⧸ I) := Ideal.Quotient.field I
  let J := I.map (regularInclusion L N hn)
  let _ : Nontrivial (L ⊗[ℚ] (B ⧸ I)) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℚ L (B ⧸ I)
      (algebraMap ℚ L).injective (algebraMap ℚ (B ⧸ I)).injective
  have ne : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp ((fiberEquiv L N hn I).injective.nontrivial)
  obtain ⟨Q,hm,hq⟩ := J.exists_le_maximal ne
  have hQ : Q ≠ ⊥ := by
    obtain ⟨a, ha, hne⟩ := v.asIdeal.ne_bot_iff.mp v.ne_bot
    intro hbot
    have mem : regularInclusion L N hn a ∈ Q := hq (Ideal.mem_map_of_mem _ ha)
    rw [hbot, Ideal.mem_bot] at mem
    exact hne ((inclusion_injective L N hn) (mem.trans (map_zero _).symm))
  have hin : I ≤ Q.under B := Ideal.map_le_iff_le_comap.mp hq
  have hneq : Q.under B ≠ ⊤ := (Q.comap_isPrime (algebraMap B BL)).ne_top'
  let hOver : Q.LiesOver I := ⟨v.isMaximal.eq_of_le hneq hin⟩
  exact ⟨⟨Q, hm.isPrime, hQ⟩, hOver⟩

/-- At points lying above the generic point every nonzero rational function
has order zero, even for transcendental extensions of constants. -/
theorem valuation_over_generic (w : HeightOneSpectrum BL) (hg : w.asIdeal.under B = ⊥)
    (x : K) (hx : x ≠ 0) :
    w.valuation E (FourierGalois.rationalInclusion L N hn x) = 1 := by
  have reg (a : B) (ha : a ≠ 0) :
      w.valuation E (FourierGalois.rationalInclusion L N hn (algebraMap B K a)) = 1 := by
    change w.valuation E (algebraMap BL E (algebraMap B BL a)) = 1
    apply w.valuation_eq_one_iff_notMem.mpr
    change a ∉ w.asIdeal.under B
    simpa only [hg, Ideal.mem_bot] using ha
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have na : a ≠ 0 := by rintro rfl; simp at hx
  have nb := nonZeroDivisors.ne_zero hb
  simp only [map_div₀,reg a na,reg b nb,div_one]

/-- For a nonzero rational function one may test open-divisor divisibility
after any extension of constants, in particular over the p-adic complex numbers. -/
theorem orders_divisible_iff (x : K) (hx : x ≠ 0) (n : ℤ) :
    (∀ v : HeightOneSpectrum B, n ∣ -WithZero.log (v.valuation K x)) ↔
      ∀ w : HeightOneSpectrum BL, n ∣ -WithZero.log (w.valuation E (FourierGalois.rationalInclusion L N hn x)) := by
  constructor
  · intro h w
    by_cases hg : w.asIdeal.under B = ⊥
    · simp [valuation_over_generic L N hn w hg x hx]
    · let v : HeightOneSpectrum B := ⟨w.asIdeal.under B,w.asIdeal.comap_isPrime _,hg⟩
      let _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
      rw [valuation_after_baseChange L N hn v w]
      exact h v
  · intro h v
    obtain ⟨w,hOver⟩ := exists_above L N hn v
    exact valuation_after_baseChange L N hn v w x ▸ h w

/-- The divisor predicate used in the Fourier root construction may be
verified on the entire finite-j chart over L. -/
theorem fourier_orders_iff (x : IntegralFourier.jField N) (hx : x.val ≠ 0) (n : ℕ) :
    FourierDivisor.OrdersDivisible hn x n ↔
      ∀ w : HeightOneSpectrum (affineRing L N hn), (n : ℤ) ∣ -WithZero.log
        (w.valuation E (FourierGalois.rationalInclusion L N hn (FourierDivisor.function hn x))) := by
  have ne : FourierDivisor.function hn x ≠ 0 :=
    (map_ne_zero (FourierDivisor.functionHom hn)).mpr (fun h ↦ hx (congrArg Subtype.val h))
  exact orders_divisible_iff L N hn _ ne n

end OggCES.J0.GeometricOpenFiber
