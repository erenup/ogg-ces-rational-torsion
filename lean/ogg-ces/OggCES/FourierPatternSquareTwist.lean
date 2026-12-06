import OggCES.GeometricFourierRadicalPair
import OggCES.SupportedRationalFactor

/-! # The Fourier pattern and geometric orders of a rational square twist -/

noncomputable section
open AlgebraicCurve ModularCurve
namespace OggCES.J0.RationalFourier
variable (N p : ℕ) [NeZero N] [Fact p.Prime]
local notation "F₀" => modularFunctionFieldFull N
local notation "Qbar" => AlgebraicClosure ℚ
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀

/-- The Euler pattern of the expansion of a nonzero rational modular function. -/
def rationalPattern : Additive F₀ˣ →+ (ℕ → ZMod p) :=
  (Weierstrass.pattern p).comp (Units.map (fourierFraction N p).toMonoidHom).toAdditive

theorem rationalPattern_constant (c : ℚˣ) :
    rationalPattern N p (.ofMul (Units.map (algebraMap ℚ F₀).toMonoidHom c)) = 0 := by
  let z := Units.map (algebraMap ℚ (IntegralFourier.jField N)).toMonoidHom c
  have e : Units.map (fourierFraction N p).toMonoidHom (Units.map (algebraMap ℚ F₀).toMonoidHom c) =
      ((IntegralFourier.padic p).comp (IntegralFourier.fourier N) (.ofMul z)).toMul := by
    apply Units.ext
    change IntegralFourier.specialize ℤ_[p] ((fieldEquiv N).symm (algebraMap ℚ F₀ c.val)).val =
      IntegralFourier.specialize ℤ_[p] ((algebraMap ℚ (IntegralFourier.jField N) c.val).val)
    have eqn : (fieldEquiv N).symm.toRingHom.comp (algebraMap ℚ F₀) = algebraMap ℚ (IntegralFourier.jField N) :=
      Subsingleton.elim _ _
    exact congrArg (fun t : IntegralFourier.jField N ↦ IntegralFourier.specialize ℤ_[p] t.val)
      (DFunLike.congr_fun eqn c.val)
  change Weierstrass.pattern p (.ofMul (Units.map (fourierFraction N p).toMonoidHom
    (Units.map (algebraMap ℚ F₀).toMonoidHom c))) = 0
  rw [e]
  exact PadicDisc.rational_constant_pattern p N c

private theorem map_square_twist {G M : Type*} [CommGroup G] [AddCommGroup M]
    (P : Additive G →+ M) (a f h : G) (constant : P (.ofMul a) = 0)
    (twice : 2 • P (.ofMul h) = 0) :
    P (.ofMul (a*f/h^2)) = P (.ofMul f) := by
  change P (.ofMul a + .ofMul f - 2 • .ofMul h) = _
  rw [map_sub,map_add,map_nsmul,constant,twice,zero_add,sub_zero]

/-- A rational scalar and a meromorphic square do not affect the pattern in characteristic two. -/
theorem dyadicPattern_square_twist (a : ℚˣ) (κ h : F₀ˣ) :
    rationalPattern N 2 (.ofMul (Units.map (algebraMap ℚ F₀).toMonoidHom a * κ/h^2)) =
      rationalPattern N 2 (.ofMul κ) := by
  apply map_square_twist _ _ _ _ (rationalPattern_constant N 2 a)
  ext n
  change (2:ℕ) • rationalPattern N 2 (.ofMul h) n = 0
  simp only [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

omit [NeZero N] in
/-- A rational scalar and division by a square preserve evenness at every geometric place. -/
theorem even_geometric_orders_of_square_twist (a : ℚˣ) (κ h : F₀ˣ)
    (even : ∀ v : Place Qbar Fbar, (2:ℤ) ∣ v.ord (ι κ.val)) :
    ∀ v : Place Qbar Fbar, (2:ℤ) ∣ v.ord (ι (Units.map (algebraMap ℚ F₀).toMonoidHom a * κ/h^2).val) := by
  intro v
  let c := Units.map (algebraMap ℚ F₀).toMonoidHom a
  let b := Units.map (algebraMap ℚ Qbar).toMonoidHom a
  have commute : (ι).comp (algebraMap ℚ F₀) = (algebraMap Qbar Fbar).comp (algebraMap ℚ Qbar) := Subsingleton.elim _ _
  have scalar : v.ord (ι c.val) = 0 := by
    rw [show ι c.val = algebraMap Qbar Fbar b.val from DFunLike.congr_fun commute a.val]
    exact v.ord_coe_unit (Units.map (algebraMap Qbar v.toValuationSubring).toMonoidHom b)
  obtain ⟨d,hd⟩ := even v
  have nonzero (t : F₀ˣ) : ι t.val ≠ 0 := (map_ne_zero _).mpr t.ne_zero
  have repr : ι (c * κ/h^2).val = (ι c.val * ι κ.val) * ((ι h.val)^2)⁻¹ := by
    simp only [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,map_mul,map_inv₀,map_pow]
  change (2:ℤ) ∣ v.ord (ι (c * κ/h^2).val)
  rw [repr,v.ord_mul (mul_ne_zero (nonzero c) (nonzero κ)) (inv_ne_zero (pow_ne_zero _ (nonzero h))),
    v.ord_mul (nonzero c) (nonzero κ),v.ord_inv,← zpow_natCast,v.ord_zpow,scalar,hd]
  exact ⟨d - v.ord (ι h.val),by push_cast; ring⟩

end OggCES.J0.RationalFourier

