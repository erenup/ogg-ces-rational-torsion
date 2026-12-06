import OggCES.CubicTowerScalars

/-! # Cubic root characters on subgroups of the integral modular group -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter ReflectedFourier
open scoped MatrixGroups

theorem act_mul (g h : SL(2,ℤ)) (x : tower) :
    modularGroupAction (g*h) x = modularGroupAction g (modularGroupAction h x) := by
  rw [map_mul]; rfl

theorem act_scalar (g : SL(2,ℤ)) (u : MuThree) :
    modularGroupAction g (towerScalar u) = towerScalar u := slash_towerScalar g⁻¹ u

theorem act_reflect (g : SL(2,ℤ)) (y : tower) :
    modularGroupAction g (towerConjugation y) =
      towerConjugation (modularGroupAction (conjugateMatrix g) y) := by
  simpa only [modularGroupAction,MonoidHom.coe_mk,OneHom.coe_mk,map_inv] using modularSlash_reflection g⁻¹ y

/-- The geometric action is the left action by inverse slash. -/
def Multiplier (H : Subgroup SL(2,ℤ)) (y : tower) (χ : H →* MuThree) : Prop :=
  ∀ g : H, modularGroupAction g.val y = towerScalar (χ g)*y

theorem multiplier_unique {H : Subgroup SL(2,ℤ)} {y : tower} (ny : y ≠ 0)
    {χ ψ : H →* MuThree} (hx : Multiplier H y χ) (hp : Multiplier H y ψ) : χ = ψ := by
  ext g : 1
  exact towerScalar_injective (mul_right_cancel₀ ny ((hx g).symm.trans (hp g)))

theorem multiplier_exists {H : Subgroup SL(2,ℤ)} (y : tower) (ny : y ≠ 0)
    (fixed : ∀ g : H, modularGroupAction g.val (y^3) = y^3) :
    ∃ χ : H →* MuThree, Multiplier H y χ := by
  have scalar (g : H) : ∃ u : MuThree, modularGroupAction g.val y = towerScalar u*y := by
    obtain ⟨u,eqn,_⟩ := existsUnique_towerScalar (y:=modularGroupAction g.val y / y)
      (by rw [div_pow,← map_pow,fixed,div_self (pow_ne_zero _ ny)])
    exact ⟨u,by rw [eqn,div_mul_cancel₀ _ ny]⟩
  choose rot law using scalar
  refine ⟨{toFun:=rot,map_one':=?_,map_mul':=?_},law⟩
  · apply towerScalar_injective
    apply mul_right_cancel₀ ny
    rw [map_one,one_mul,← law,Subgroup.coe_one,map_one]; rfl
  · intro g h
    apply towerScalar_injective
    apply mul_right_cancel₀ ny
    rw [← law,Subgroup.coe_mul,act_mul,law h,map_mul,act_scalar,law g,map_mul]
    ring

theorem multiplier_congr_cube {H : Subgroup SL(2,ℤ)} {y z : tower} (ny : y ≠ 0) (pow : z^3=y^3)
    {χ : H →* MuThree} (law : Multiplier H y χ) : Multiplier H z χ := by
  obtain ⟨u,eqn,_⟩ := existsUnique_towerScalar (y:=z/y) (by rw [div_pow,pow,div_self (pow_ne_zero _ ny)])
  have rep : z = towerScalar u*y := by rw [eqn,div_mul_cancel₀ _ ny]
  intro g
  rw [rep,map_mul,act_scalar,law g,mul_left_comm]

theorem multiplier_div {H : Subgroup SL(2,ℤ)} {x y : tower} {χ ψ : H →* MuThree}
    (hx : Multiplier H x χ) (hy : Multiplier H y ψ) : Multiplier H (x/y) (χ/ψ) := by
  intro g
  rw [map_div₀,hx g,hy g,MonoidHom.div_apply,map_div]
  exact mul_div_mul_comm .. 

theorem multiplier_mul {H : Subgroup SL(2,ℤ)} {x y : tower} {χ ψ : H →* MuThree}
    (hx : Multiplier H x χ) (hy : Multiplier H y ψ) : Multiplier H (x*y) (χ*ψ) := by
  intro g
  rw [map_mul,hx g,hy g,MonoidHom.mul_apply,map_mul]
  ring

theorem multiplier_period {H : Subgroup SL(2,ℤ)} {y : tower} (ny : y ≠ 0) {χ : H →* MuThree}
    (law : Multiplier H y χ) : ∃ m : ℕ+, ∀ g : H, g.val ∈ CongruenceSubgroup.Gamma m → χ g = 1 := by
  obtain ⟨m,mem⟩ := exists_principal_fixed y
  refine ⟨m,fun g hg ↦ towerScalar_injective (mul_right_cancel₀ ny ?_)⟩
  rw [← law g,map_one,one_mul]
  exact mem g.val⁻¹ ((CongruenceSubgroup.Gamma m).inv_mem hg)

end OggCES.J0.CubicDescent
