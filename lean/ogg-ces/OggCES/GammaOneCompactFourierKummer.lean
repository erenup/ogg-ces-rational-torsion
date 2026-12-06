import OggCES.GammaOneTwoCuspRootDescent
import OggCES.GammaOneCongruenceRadicals
import OggCES.GammaOnePrescribedPower
import OggCES.GammaOneHeckeQuotient

/-! # The normalized Fourier expansion detects rational prime torsion on J₁(N) -/

noncomputable section
namespace OggCES.J1.Fourier
open AlgebraicCurve ModularCurve ModularGroup OggCES.J1.Cuspidal
open OggCES.J1.HeckeRelation

variable (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime]
local notation "C" => AlgebraicClosure ℚ
local notation "F" => x1FunctionField N
local notation "ι" => rationalFunctionHom F
local notation "J" => rationalJOne N

/-- Under divisibility on the open curve and at infinity and zero, vanishing
of the mod-ℓ Euler pattern characterizes rational scalar times ℓ-th powers.
This also holds when ℓ divides the level. -/
theorem pattern_zero_iff_two_cusp_power (f : Fˣ)
    (interior : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) → (ℓ : ℤ) ∣ v.ord (ι f.val))
    (infty : (ℓ : ℤ) ∣ (infinityPlace N).ord (ι f.val))
    (zero : (ℓ : ℤ) ∣ (fourierCuspPlace N S).ord (ι f.val)) :
    pattern N ℓ (.ofMul f) = 0 ↔
      ∃ (c : ℚˣ) (h : Fˣ), f = Units.map (algebraMap ℚ F).toMonoidHom c * h^ℓ := by
  constructor
  · intro vanished
    have root := (congruence_radicals_of_pattern N ℓ 1 one_pos f interior).1 vanished
    obtain ⟨h,c,hc,eqn⟩ := rational_factor_of_two_cusp_orders N (Fact.out : ℓ.Prime).pos f root infty zero
    exact ⟨Units.mk0 c hc,h,Units.ext eqn⟩
  · rintro ⟨c,h,rfl⟩
    exact pattern_zero_of_scalar_power h c

/-- If div(f) = ℓD, the zero Euler pattern gives a rational generator for D. -/
theorem principal_divisor_of_zero_pattern (D : Divisor C (x1FunctionFieldBar N)) (f : Fˣ)
    (orders : ∀ v : GeometricPlace N, v.ord (ι f.val) = (ℓ : ℤ)*D v)
    (vanished : pattern N ℓ (.ofMul f) = 0) :
    ∃ h : Fˣ, ∀ v : GeometricPlace N, D v = v.ord (ι h.val) := by
  have div (v : GeometricPlace N) : (ℓ : ℤ) ∣ v.ord (ι f.val) := ⟨D v, orders v⟩
  obtain ⟨c,h,eqn⟩ := (pattern_zero_iff_two_cusp_power N ℓ f (fun v _ => div v) (div _) (div _)).mp vanished
  have val : f.val = (c.val : F)*h.val^ℓ := congrArg Units.val eqn
  have constant : ι (c.val : F) = algebraMap C (x1FunctionFieldBar N) (c.val : C) := by rw [map_ratCast,map_ratCast]
  have cn : (c.val : C) ≠ 0 := by exact_mod_cast c.ne_zero
  have nh := (map_ne_zero ι).mpr h.ne_zero
  refine ⟨h,fun v => ?_⟩
  have ord := orders v
  rw [val,map_mul,map_pow,constant,v.ord_mul ((map_ne_zero _).mpr cn) (pow_ne_zero _ nh),
    ConstantReduction.ord_algebraMap v cn,zero_add,← zpow_natCast,v.ord_zpow] at ord
  exact (mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) ord).symm

/-- The rational kernel of multiplication by ℓ. -/
def rationalPrimeTorsion : AddSubgroup J := (ℓ • AddMonoidHom.id J).ker

/-- A rational function whose divisor is ℓ times a representative of x. -/
def PresentsPoint (x : J) (f : Fˣ) : Prop :=
  ∃ D : GeometricDegreeZero N, Pic0.mk D = x.val ∧
    ∀ v : GeometricPlace N, v.ord (ι f.val) = (ℓ : ℤ)*D.val v

omit [Fact ℓ.Prime] in
private theorem exists_presenting_function (x : rationalPrimeTorsion N ℓ) :
    ∃ f : Fˣ, PresentsPoint N ℓ x.val f := by
  obtain ⟨D,rep,fixed⟩ := exists_invariant_divisor N x.val
  have kill : ℓ • x.val = 0 := x.property
  have zero : Pic0.mk (ℓ • D) = 0 := by
    change (QuotientAddGroup.mk' _) (ℓ • D) = 0
    rw [map_nsmul,show (QuotientAddGroup.mk' _) D = x.val.val from rep]
    exact ((rationalJOne N).subtype.map_nsmul ℓ x.val).symm.trans
      ((congrArg (rationalJOne N).subtype kill).trans (map_zero _))
  have principal := (QuotientAddGroup.eq_zero_iff _).mp zero
  obtain ⟨f,nf,orders⟩ := exists_rational_generator N (ℓ • D.val) principal
    (fun σ => by rw [smul_comm,fixed σ])
  refine ⟨Units.mk0 f nf,D,rep,fun v => ?_⟩
  change v.ord (ι f) = (ℓ : ℤ)*D.val v
  simpa only [Finsupp.smul_apply,nsmul_eq_mul] using (orders v).symm

omit [NeZero N] [Fact ℓ.Prime] in
theorem PresentsPoint.mul {x y : J} {f g : Fˣ} (hf : PresentsPoint N ℓ x f)
    (hg : PresentsPoint N ℓ y g) : PresentsPoint N ℓ (x+y) (f*g) := by
  obtain ⟨D,dx,df⟩ := hf
  obtain ⟨E,ey,eg⟩ := hg
  refine ⟨D+E,?_,fun v => ?_⟩
  · change (QuotientAddGroup.mk' _) (D+E) = x.val+y.val
    rw [map_add,show (QuotientAddGroup.mk' _) D = x.val from dx,show (QuotientAddGroup.mk' _) E = y.val from ey]
  · change v.ord (ι (f.val*g.val)) = (ℓ : ℤ)*(D.val v+E.val v)
    rw [map_mul,v.ord_mul ((map_ne_zero _).mpr f.ne_zero) ((map_ne_zero _).mpr g.ne_zero),df,eg,mul_add]

theorem PresentsPoint.pattern_eq {x : J} {f g : Fˣ} (hf : PresentsPoint N ℓ x f)
    (hg : PresentsPoint N ℓ x g) : pattern N ℓ (.ofMul f) = pattern N ℓ (.ofMul g) := by
  obtain ⟨D,dx,df⟩ := hf
  obtain ⟨E,ex,eg⟩ := hg
  obtain ⟨c,h,eqn⟩ := proportional_power_of_same_divided_class N (Fact.out : ℓ.Prime).pos f g D E
    (dx.trans ex.symm) df eg
  rw [eqn,show Units.map (algebraMap ℚ F).toMonoidHom c*(g*h^ℓ) =
    (Units.map (algebraMap ℚ F).toMonoidHom c*h^ℓ)*g by ac_rfl,
    ofMul_mul,map_add,pattern_zero_of_scalar_power,zero_add]

private def representingUnit (x : rationalPrimeTorsion N ℓ) : Fˣ := (exists_presenting_function N ℓ x).choose

omit [Fact ℓ.Prime] in
private theorem representingUnit_spec (x : rationalPrimeTorsion N ℓ) :
    PresentsPoint N ℓ x.val (representingUnit N ℓ x) := (exists_presenting_function N ℓ x).choose_spec

/-- The Euler pattern of a rational Kummer presentation as an additive invariant. -/
def rationalTorsionPattern : rationalPrimeTorsion N ℓ →+ (ℕ → ZMod ℓ) :=
  AddMonoidHom.mk' (fun x => pattern N ℓ (.ofMul (representingUnit N ℓ x))) (by
    intro x y
    exact (PresentsPoint.pattern_eq N ℓ (representingUnit_spec N ℓ (x+y))
      (PresentsPoint.mul N ℓ (representingUnit_spec N ℓ x) (representingUnit_spec N ℓ y))).trans
      (map_add (pattern N ℓ) (Additive.ofMul (representingUnit N ℓ x)) (Additive.ofMul (representingUnit N ℓ y))))

theorem rationalTorsionPattern_of_presentation (x : rationalPrimeTorsion N ℓ) (f : Fˣ)
    (hf : PresentsPoint N ℓ x.val f) : rationalTorsionPattern N ℓ x = pattern N ℓ (.ofMul f) :=
  PresentsPoint.pattern_eq N ℓ (representingUnit_spec N ℓ x) hf

/-- For every positive level and every prime, even one dividing the level, the
geometric compact divisor and the Fourier expansion detect rational ℓ-torsion. -/
theorem rationalTorsionPattern_injective : Function.Injective (rationalTorsionPattern N ℓ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x vanished
  obtain ⟨D,rep,ord⟩ := representingUnit_spec N ℓ x
  obtain ⟨h,principal⟩ := principal_divisor_of_zero_pattern N ℓ D.val (representingUnit N ℓ x) ord vanished
  have zero : Pic0.mk D = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨ι h.val,(map_ne_zero _).mpr h.ne_zero,principal⟩
  exact Subtype.ext (Subtype.ext (rep.symm.trans zero))

end OggCES.J1.Fourier

