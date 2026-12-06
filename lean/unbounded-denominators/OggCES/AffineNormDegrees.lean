module

public import OggCES.PointedWeilLocalization
public import OggCES.NormPushforward
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.AdjoinRoot

/-! Residue-weighted principal divisors on the finite chart of a cover of the
projective line. Their degree is the ordinary rational-function degree of the
field norm. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CompactWeil
open IsDedekindDomain NormPushforward
open scoped Polynomial RatFunc

variable (k : Type) [Field k]
variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra k R]

def affineDegree : (HeightOneSpectrum R →₀ ℤ) →+ ℤ :=
  Finsupp.weight (R := ℤ) (fun v : HeightOneSpectrum R ↦ (Module.finrank k (R ⧸ v.asIdeal) : ℤ))

omit [IsDedekindDomain R] in
@[simp] theorem affineDegree_single (v : HeightOneSpectrum R) (n : ℤ) :
    affineDegree k R (Finsupp.single v n) = n * Module.finrank k (R ⧸ v.asIdeal) := by
  simp [affineDegree,Finsupp.weight_apply]

variable (S : Type) [CommRing S] [IsDedekindDomain S] [Algebra k S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] [IsScalarTower k R S]

omit [Module.IsTorsionFree R S] in
theorem affineDegree_push (d : HeightOneSpectrum S →₀ ℤ) :
    affineDegree k R (pushDivisor R S d) = affineDegree k S d := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp [hd,he]
  | single w n =>
    let v := w.under R
    let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    let : w.asIdeal.IsMaximal := w.isMaximal
    let : v.asIdeal.IsMaximal := v.isMaximal
    let : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field _
    let : Field (S ⧸ w.asIdeal) := Ideal.Quotient.field _
    have h := Module.finrank_mul_finrank k (R ⧸ v.asIdeal) (S ⧸ w.asIdeal)
    rw [push_single,affineDegree_single,affineDegree_single,
      Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal,← h,Nat.cast_mul]
    ring

theorem idealDivisor_polynomial_degree (p : k[X]) :
    affineDegree k k[X] (idealDivisor (Ideal.span {p})) = p.natDegree := by
  classical
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [Ideal.span_singleton_zero,show (⊥ : Ideal k[X]) = 0 from rfl,idealDivisor_zero,map_zero,
      Polynomial.natDegree_zero,Nat.cast_zero]
  | h₂ a ha =>
    rw [Ideal.span_singleton_eq_top.mpr ha,← Ideal.one_eq_top,idealDivisor_one,map_zero,
      Polynomial.natDegree_eq_zero_of_isUnit ha,Nat.cast_zero]
  | h₃ a p na hp ih =>
    let w : HeightOneSpectrum k[X] :=
      ⟨Ideal.span {p},(Ideal.span_singleton_prime hp.ne_zero).mpr hp,
        fun e ↦ hp.ne_zero (Ideal.span_singleton_eq_bot.mp e)⟩
    rw [← Ideal.span_singleton_mul_span_singleton,idealDivisor_mul
      (fun e ↦ hp.ne_zero (Ideal.span_singleton_eq_bot.mp e))
      (fun e ↦ na (Ideal.span_singleton_eq_bot.mp e)),map_add,ih,
      show idealDivisor (Ideal.span {p}) = _ from idealDivisor_prime w,
      affineDegree_single,one_mul,Polynomial.natDegree_mul hp.ne_zero na,Nat.cast_add]
    change (Module.finrank k (k[X] ⧸ Ideal.span {p}) : ℤ) + _ = _
    rw [finrank_quotient_span_eq_natDegree]

theorem affineDegree_ratFunc (x : RatFunc k) (hx : x ≠ 0) :
    affineDegree k k[X] (NormPushforward.principal (R := k[X]) x hx) = x.intDegree := by
  have ha := RatFunc.num_ne_zero hx
  have hb := x.denom_ne_zero
  have za : algebraMap k[X] k⟮X⟯ x.num ≠ 0 := by simpa using (IsFractionRing.injective k[X] k⟮X⟯).ne ha
  have zb : algebraMap k[X] k⟮X⟯ x.denom ≠ 0 := by simpa using (IsFractionRing.injective k[X] k⟮X⟯).ne hb
  rw [principal_congr (RatFunc.num_div_denom x).symm hx (div_ne_zero za zb),
    principal_div _ _ za zb,map_sub,principal_integral _ ha,principal_integral _ hb,
    idealDivisor_polynomial_degree,idealDivisor_polynomial_degree]
  rfl

variable (A F : Type) [CommRing A] [IsDedekindDomain A] [Field F]
  [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A]
  [Module.IsTorsionFree k[X] A] [Algebra A F] [IsFractionRing A F]
  [Algebra k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
  [IsScalarTower k[X] A F] [FiniteDimensional (RatFunc k) F]

/-- The contribution of every finite place of the affine normalization equals
the order of the pole at infinity of the field norm, counted with sign. -/
theorem affineDegree_principal_norm [CharZero k] (x : F) (hx : x ≠ 0) :
    affineDegree k A (NormPushforward.principal (R := A) x hx) =
      (Algebra.norm (RatFunc k) x).intDegree := by
  rw [← affineDegree_push k k[X] A,
    ← norm_principal_charZero k[X] A (RatFunc k) F x hx,affineDegree_ratFunc]

open GlobalTate NormalizedCharts AlgebraicGeometry
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable
variable [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "A₀" => affineRing k N hn
local notation "K₀" => field k N hn
local notation "C₀" => model k N hn

local instance constantsOnAffine : Algebra k A₀ := ((algebraMap k[X] A₀).comp (algebraMap k k[X])).toAlgebra

local instance : IsScalarTower k k[X] A₀ := IsScalarTower.of_algebraMap_eq' rfl

theorem finiteChart_degree_principal (u : Additive (C₀).functionFieldˣ) :
    affineDegree k A₀ (restrict k N hn (principal k N hn u)) =
      (Algebra.norm (RatFunc k) (modelFunctionField k N hn u.toMul.val)).intDegree := by
  let x := modelFunctionField k N hn u.toMul.val
  have hx : x ≠ 0 := by simp [x]
  have h : restrict k N hn (principal k N hn u) =
      NormPushforward.principal (R := A₀) x hx := by
    ext v
    exact restrict_principal k N hn u v
  let : Module.IsTorsionFree k[X] A₀ := Module.isTorsionFree_iff_algebraMap_injective.mpr <|
    Function.Injective.of_comp (f := algebraMap A₀ K₀) (by
      rw [← RingHom.coe_comp,← IsScalarTower.algebraMap_eq k[X] A₀ K₀,
        IsScalarTower.algebraMap_eq k[X] (RatFunc k) K₀]
      exact (algebraMap (RatFunc k) K₀).injective.comp (IsFractionRing.injective k[X] (RatFunc k)))
  rw [h,affineDegree_principal_norm]

end OggCES.J0.CompactWeil
