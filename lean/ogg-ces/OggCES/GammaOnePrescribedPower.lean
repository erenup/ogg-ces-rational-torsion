import OggCES.GammaOneCompactKummer
import OggCES.GammaOneYangIndependence

/-! # A prescribed radicand for the same half-divisor class on X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open ModularCurve AlgebraicCurve
variable (N : ℕ) [NeZero N]
local notation "Fone" => x1FunctionField N
local notation "Fbar" => x1FunctionFieldBar N
local notation "I" => rationalFunctionHom Fone
local notation "C" => AlgebraicClosure ℚ

omit [NeZero N] in
/-- The order of a meromorphic frame determines the class of its half-divisor.
Here the frame divisor is allowed to be any representative of the prescribed class. -/
theorem half_class_from_frame_orders (D E : GeometricDegreeZero N) (d : Divisor C Fbar)
    (same : (QuotientAddGroup.mk d : Pic C Fbar) = QuotientAddGroup.mk D.val)
    (a : Fbarˣ) (orders : ∀ w : GeometricPlace N, E.val w = d w + w.ord a.val) :
    Pic0.mk E = Pic0.mk D := by
  have principal : Divisor.IsPrincipal (E.val-d) := by
    refine ⟨a.val,a.ne_zero,fun w ↦ ?_⟩
    change E.val w - d w = w.ord a.val
    rw [orders]
    abel
  have eqn : (QuotientAddGroup.mk E.val : Pic C Fbar) = QuotientAddGroup.mk d :=
    QuotientAddGroup.eq_iff_sub_mem.mpr principal
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (show E.val - D.val ∈ Divisor.principal from
    QuotientAddGroup.eq_iff_sub_mem.mp (eqn.trans same))

/-- Two rational functions with n-divisible divisors and the same divided
divisor class differ by a rational scalar and a rational n-th power. -/
theorem proportional_power_of_same_divided_class {n : ℕ} (pos : 0<n)
    (f g : Foneˣ) (D E : GeometricDegreeZero N) (same : Pic0.mk D = Pic0.mk E)
    (ordF : ∀ w : GeometricPlace N, w.ord (I f.val) = (n:ℤ)*D.val w)
    (ordG : ∀ w : GeometricPlace N, w.ord (I g.val) = (n:ℤ)*E.val w) :
    ∃ (c : ℚˣ) (h : Foneˣ), f = Units.map (algebraMap ℚ Fone).toMonoidHom c * (g*h^n) := by
  have zero : Pic0.mk (D-E) = 0 := by
    change (QuotientAddGroup.mk' _) (D-E) = 0
    rw [map_sub,sub_eq_zero]
    exact same
  have orders (w : GeometricPlace N) : (n:ℤ)*(D-E).val w = w.ord (I (f/g).val) := by
    let o := Yang.geometricOrderHom (N:=N) w
    have hf : o (.ofMul f) = (n:ℤ)*D.val w := ordF w
    have hg : o (.ofMul g) = (n:ℤ)*E.val w := ordG w
    change (n:ℤ)*(D.val w-E.val w) = o (.ofMul (f/g))
    rw [ofMul_div,map_sub,hf,hg,mul_sub]
  obtain ⟨c,h,eqn⟩ := scalar_power_of_principal_divisor N pos (f/g) (D-E) zero orders
  exact ⟨c,h,(div_eq_iff_eq_mul.mp eqn).trans (by ac_rfl)⟩

end OggCES.J1.Cuspidal

