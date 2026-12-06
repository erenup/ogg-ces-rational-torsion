import OggCES.GammaOneDiamondOrders

/-! # The diamond group acting on the geometric curve -/

noncomputable section
namespace OggCES.J1.Diamond

open AlgebraicCurve ModularCurve
local notation "C" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N]

/-- All diamonds act as one group on the geometric function field, its places
and its divisor classes. -/
def pointActionHom : (ZMod N)ˣ →* SemilinearAut C (x1FunctionFieldBar N) where
  toFun := pointAction N
  map_one' := by
    unfold pointAction
    rw [inv_one,pullback_one]
    change SemilinearAut.ofAlgAut (geomAut C (x1FunctionField N) 1) = 1
    rw [map_one,map_one]
  map_mul' a b := by
    have e : pullback N (a*b)⁻¹ = pullback N a⁻¹ * pullback N b⁻¹ := by
      apply AlgEquiv.ext
      intro x
      rw [mul_inv_rev,mul_comm b⁻¹ a⁻¹,pullback_mul]
      rfl
    unfold pointAction
    rw [e,map_mul,map_mul]

theorem pointAction_one : pointAction N 1 = 1 := (pointActionHom N).map_one

theorem pointAction_mul (d e : (ZMod N)ˣ) :
    pointAction N (d*e) = pointAction N d * pointAction N e := (pointActionHom N).map_mul d e

theorem pointAction_inv (d : (ZMod N)ˣ) : pointAction N d⁻¹ = (pointAction N d)⁻¹ :=
  map_inv (pointActionHom N) d

/-- The two signs induce identical maps on the actual geometric curve. -/
theorem pointAction_neg (d : (ZMod N)ˣ) : pointAction N (-d) = pointAction N d := by
  unfold pointAction
  rw [inv_neg,pullback_neg]

end OggCES.J1.Diamond

