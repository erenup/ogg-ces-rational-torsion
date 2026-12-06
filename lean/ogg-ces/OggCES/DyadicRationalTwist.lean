import RationalModularFunctions

/-! # Comparing prescribed rational radicands on the actual modular function field -/

noncomputable section
namespace ModularCurve
open AlgebraicCurve

variable (N : ℕ) [NeZero N]
local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀

/-- Two rational functions with equal orders at all geometric places have
a rational constant ratio. It is the constant Fourier coefficient of the
ratio at infinity. -/
theorem rational_constant_ratio_of_orders (u v : F₀) (hu : u ≠ 0) (hv : v ≠ 0)
    (orders : ∀ w : Place Qbar Fbar, w.ord (ι u) = w.ord (ι v)) :
    ∃ c : ℚ, c ≠ 0 ∧ u = algebraMap ℚ F₀ c * v := by
  have hu' : ι u ≠ 0 := (map_ne_zero _).mpr hu
  have hv' : ι v ≠ 0 := (map_ne_zero _).mpr hv
  obtain ⟨a, ha, he⟩ := eq_const_mul_of_forall_ord_eq N hu' hv' orders
  let q := u/v
  have hq : ι q = algebraMap Qbar Fbar a := by
    change ι (u/v) = _
    rw [map_div₀, div_eq_iff hv', he]
  let c := (q : LaurentSeries ℚ).coeff 0
  have coeff : algebraMap ℚ Qbar c = a := calc
    _ = ((ι q : Fbar) : LaurentSeries Qbar).coeff 0 := (coeffEmb_coeff Qbar q.val 0).symm
    _ = _ := by
      rw [hq]
      change (algebraMap Qbar (LaurentSeries Qbar) a).coeff 0 = a
      rw [algebraMap_laurentSeries_eq_single]
      simp
  have commute : (rationalFunctionHom F₀).comp (algebraMap ℚ F₀) = algebraMap ℚ Fbar :=
    Subsingleton.elim _ _
  have qbase : q = algebraMap ℚ F₀ c := by
    apply (rationalFunctionHom F₀).injective
    rw [hq, ← coeff, ← IsScalarTower.algebraMap_apply ℚ Qbar Fbar]
    exact (congrArg (fun φ : ℚ →+* Fbar ↦ φ c) commute).symm
  exact ⟨c, fun hz ↦ ha (coeff.symm.trans (hz ▸ map_zero _)), (div_eq_iff hv).mp qbase⟩

/-- For arbitrary prescribed rational radicands whose divided divisors are
invariant representatives of the same Jacobian point, both the rescaling
function and the scalar can be chosen over the rational field. -/
theorem rational_twist_of_equivalent_geometric_divisors
    (D E : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (dFixed : ∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val)
    (eFixed : ∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • E.val = E.val)
    (same : Pic0.mk D = Pic0.mk E) (n : ℕ) (u v : F₀ˣ)
    (ordU : ∀ w : Place Qbar Fbar, w.ord (ι u.val) = (n:ℤ)*D.val w)
    (ordV : ∀ w : Place Qbar Fbar, w.ord (ι v.val) = (n:ℤ)*E.val w) :
    ∃ (c : ℚˣ) (h : F₀ˣ), (∀ w : Place Qbar Fbar, w.ord (ι h.val) = D.val w-E.val w) ∧
      u.val = algebraMap ℚ F₀ c.val * (v.val*h.val^n) := by
  have principal : Divisor.IsPrincipal (D.val-E.val) := by
    change (D-E) ∈ Divisor.principal.addSubgroupOf Divisor.degZero
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (QuotientAddGroup.mk' _) (D-E) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr same
  obtain ⟨t, ht, divt⟩ := exists_rational_function_of_fixed_principal N (D.val-E.val) principal
    (fun σ ↦ by rw [smul_sub, dFixed, eFixed])
  have ordt (w : Place Qbar Fbar) : w.ord (ι t) = D.val w-E.val w := (divt w).symm
  have eqord (w : Place Qbar Fbar) : w.ord (ι u.val) = w.ord (ι (v.val*t^n)) := by
    rw [map_mul, map_pow, w.ord_mul ((map_ne_zero _).mpr v.ne_zero) (pow_ne_zero _ ((map_ne_zero _).mpr ht)),
      ← zpow_natCast, w.ord_zpow, ordt, ordU, ordV]
    ring
  obtain ⟨c, hc, eqn⟩ := rational_constant_ratio_of_orders N _ _ u.ne_zero (mul_ne_zero v.ne_zero (pow_ne_zero _ ht)) eqord
  exact ⟨Units.mk0 c hc, Units.mk0 t ht, ordt, eqn⟩

end ModularCurve
