import OggCES.GammaZeroFrickeCuspOrder
import OggCES.CubicTwoCuspDescent
import OggCES.UpstreamPrimaryFourierBounds

/-! # Ternary Kummer descent on the geometric compact modular curve -/

noncomputable section
namespace OggCES.J0.RationalFourier
open AlgebraicCurve ModularCurve IntegralFourier CubicCharacter CongruenceFourier

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "Fbar" => modularFunctionFieldBar N

/-- For an everywhere triply divisible geometric divisor, vanishing of the
normalized ternary Euler pattern gives a rational cube up to a rational scalar. -/
theorem rational_cube_of_geometric_orders (u : (jField N)ˣ)
    (orders : ∀ v : Place C Fbar, (3 : ℤ) ∣ v.ord (geometric N u.val))
    (pattern : fourierPattern 3 N (Additive.ofMul u) = 0) :
    ∃ (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧ u.val = (c : jField N)*h^3 := by
  have nz := (map_ne_zero (jField N).subtype).mpr u.ne_zero
  have openOrd : FourierDivisor.OrdersDivisible (NeZero.ne N) u.val 3 := by
    apply UpstreamModular.fourier_orders_of_geometric_places C N u.val nz
    have same : geometric N u.val = UpstreamModular.geometricFourierFunction C N u.val := by
      apply Subtype.ext
      rw [coe_geometric, UpstreamModular.coe_geometricFourierFunction]
      rfl
    intro v
    exact same ▸ orders v
  apply rational_cube_of_zero_pattern_and_cusp_orders (NeZero.pos N) u.val nz openOrd pattern
  · obtain ⟨a, ha⟩ := orders (cuspInftyBar N)
    refine ⟨a, (cuspInfty_tower_order N u.val u.ne_zero).trans ?_⟩
    exact_mod_cast ha
  · intro _
    obtain ⟨a, ha⟩ := orders (cuspZeroBar N)
    refine ⟨a, (cuspZero_order_fourier N u.val u.ne_zero).trans ?_⟩
    exact_mod_cast ha

/-- If div(u) = 3D on the geometric compact curve and the ternary pattern
vanishes, then D itself is the divisor of a rational modular function. -/
theorem principal_third_of_zero_pattern (D : Divisor C Fbar) (u : (jField N)ˣ)
    (orders : ∀ v : Place C Fbar, v.ord (geometric N u.val) = 3*D v)
    (pattern : fourierPattern 3 N (Additive.ofMul u) = 0) :
    ∃ h : jField N, h ≠ 0 ∧ ∀ v : Place C Fbar, D v = v.ord (geometric N h) := by
  obtain ⟨c,h,nc,nh,fac⟩ := rational_cube_of_geometric_orders N u (fun v => ⟨D v, orders v⟩) pattern
  have con : geometric N (c : jField N) = algebraMap C Fbar (c : C) := by rw [map_ratCast, map_ratCast]
  have hg := (map_ne_zero (geometric N)).mpr nh
  have nc' : (c : C) ≠ 0 := by exact_mod_cast nc
  refine ⟨h, nh, fun v => ?_⟩
  have ord := orders v
  rw [fac, map_mul, map_pow, con, v.ord_mul ((map_ne_zero _).mpr nc') (pow_ne_zero _ hg),
    ConstantReduction.ord_algebraMap v nc', zero_add, ← zpow_natCast, v.ord_zpow] at ord
  omega

end OggCES.J0.RationalFourier

