import OggCES.UpstreamHeckeClasses
import OggCES.GeometricFourierRadicalPair

/-! # Orders of a rational Fourier function on the geometric compact curve -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve ModularCurve NormalizedCharts CompactWeil CompactChart FourierGalois
open IntegralFourier FourierDivisor

private theorem orders_of_change {k L : Type*} [Field k] [Field L] [Algebra k L]
    {A B : IntermediateField k L} (eqn : A = B) (D : Divisor k A) (u : A)
    (orders : ∀ w : Place k B, changeDivisors eqn D w = w.ord (IntermediateField.equivOfEq eqn u)) :
    ∀ v : Place k A, D v = v.ord u := by
  subst B
  exact orders

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N
local notation "F₀" => modularFunctionFieldFull N

/-- The compact principal divisor in rational coordinates pulls back to
the actual geometric orders, including the places above the cusp divisor. -/
theorem baseChangedCycle_fourier_principal (f : Functions N) (v : Place Constants (modularFunctionFieldBar N)) :
    baseChangedCycle N (RationalLevel.principal (Nat.pos_of_ne_zero hn) f) v =
      v.ord (rationalFunctionHom F₀ (RationalFourier.fieldEquiv N f.toMul.val)) := by
  let u := Units.map (functionHom hn).toMonoidHom f.toMul
  let g := Units.map (rationalInclusion Constants N hn).toMonoidHom u
  let B := RationalLevel.principal (Nat.pos_of_ne_zero hn) f
  let D := baseChangedCycle N B
  have ords : geometricWeil N D = fourierPrincipal Constants N hn (.ofMul g) :=
    ((geometricWeil N).apply_symm_apply _).trans
      ((extends_iff_pullback_eq N hn _ _).mp (extends_principal N hn u))
  have same : IntermediateField.equivOfEq (geometric_field Constants N)
      (rationalFunctionHom F₀ (RationalFourier.fieldEquiv N f.toMul.val)) = g.val := by
    apply Subtype.ext
    change coeffEmb Constants (RationalFourier.laurent f.toMul.val.val) =
      FourierBaseChange.coefficients Constants (JFourier.asLaurent ℚ f.toMul.val.val)
    rw [coeffEmb_eq]
    rfl
  apply orders_of_change (geometric_field Constants N) D _ _ v
  intro w
  rw [same]
  exact (divisorEquiv_apply_center hn (changeDivisors (geometric_field Constants N) D) w).symm.trans
    ((DFunLike.congr_fun ords (center hn w)).trans (center_order hn w g).symm)

end OggCES.J0.UpstreamModular
