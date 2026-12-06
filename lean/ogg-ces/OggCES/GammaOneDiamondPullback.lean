import OggCES.GammaOneTowerField
import OggCES.PrimePowerTowerGalois
import Theorems.Thm_ModularCurve_diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar

/-! # Diamond pullback on the arithmetic field of X₁(N) in the congruence tower -/

noncomputable section
namespace OggCES.J1.Diamond

open OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open ModularCurve CongruenceSubgroup UpperHalfPlane ModularForm
open scoped MatrixGroups

variable (N : ℕ) [NeZero N]

private theorem generator_slash {d : ℕ} (hd : d.Coprime N)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 N) (topLeft : ((γ 0 0 : ℤ) : ZMod N) = d)
    {k : ℤ} (f g : ModularForm (Gamma1 N) k) {a b : PowerSeries ℤ}
    (ha : IsIntegralQExp f a) (hb : IsIntegralQExp g b) (nb : intSeriesC ℚ b ≠ 0) :
    let x : x1FunctionField N :=
      ⟨intSeriesC ℚ a / intSeriesC ℚ b, div_mem_qExpFunctionFieldC f g ha hb nb⟩
    (towerEmbedding N (diamondAut N d x)).val = modularSlash γ (towerEmbedding N x).val := by
  let x : x1FunctionField N :=
    ⟨intSeriesC ℚ a / intSeriesC ℚ b, div_mem_qExpFunctionFieldC f g ha hb nb⟩
  obtain ⟨D,E,F,G,A,B,hF,hG,hB,nD,nE,eqF,eqG,eqx⟩ :=
    P2MW.S_ModularCurve_exists_monoidHom_diamondAut_mem_xHFunctionField_iff.X1DiamondGalois.exists_apply_generator_eq
      (M := N) (fun d hd ↦ exists_isDiamondAut N hd) hd hγ topLeft f g ha hb nb
  obtain ⟨i,fi,vi⟩ := ratio_generator f g ha hb
  obtain ⟨j,fj,vj⟩ := ratio_generator ((E : ℂ) • F) ((D : ℂ) • G) hF hG
  have xi : (towerEmbedding N x).val = i.value := Subtype.ext vi.symm
  have xj : (towerEmbedding N (diamondAut N d x)).val = j.value := by
    dsimp only [x]
    rw [eqx]
    exact Subtype.ext vj.symm
  change (towerEmbedding N (diamondAut N d x)).val = modularSlash γ (towerEmbedding N x).val
  rw [xj,xi,modularSlash_value]
  apply TowerGenerator.value_eq_of_function_eq
  rw [fj,TowerGenerator.slash_f,fi]
  funext z
  simp only [Pi.div_apply, FunLike.coe_smul, eqF, eqG, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc]
  rw [mul_comm (E : ℂ) (D : ℂ),mul_div_mul_left _ _ (mul_ne_zero (by exact_mod_cast nD) (by exact_mod_cast nE))]
  simp only [SL_slash_apply,Pi.div_apply,neg_zero,zpow_zero,mul_one,
    mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ z))]

/-- With the upper-left indexing of the upstream automorphism, its action is
the analytic slash by any representative on every rational function. -/
theorem tower_diamondAut {d : ℕ} (hd : d.Coprime N) {γ : SL(2,ℤ)}
    (hγ : γ ∈ Gamma0 N) (topLeft : ((γ 0 0 : ℤ) : ZMod N) = d) (x : x1FunctionField N) :
    (towerEmbedding N (diamondAut N d x)).val = modularSlash γ (towerEmbedding N x).val := by
  let ι := (slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N)
  let lhs := ι.comp (diamondAut N d).toRingHom
  let rhs := (modularSlash γ).toRingHom.comp ι
  change lhs x = rhs x
  obtain ⟨y,hy⟩ := x
  change y ∈ IntermediateField.adjoin ℚ (intFormRatiosC ℚ (Gamma1 N)) at hy
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨k,f,g,a,b,ha,hb,nb,rfl⟩ := hy
    exact generator_slash N hd hγ topLeft f g ha hb nb
  | algebraMap c =>
    let inclusion := (algebraMap ℚ (LaurentSeries ℚ)).codRestrict (x1FunctionField N)
      (fun a ↦ IntermediateField.algebraMap_mem _ a)
    exact RingHom.congr_fun (Subsingleton.elim (lhs.comp inclusion) (rhs.comp inclusion)) c
  | add y z hy hz iy iz =>
    change lhs (⟨y,hy⟩ + ⟨z,hz⟩) = rhs (⟨y,hy⟩ + ⟨z,hz⟩)
    rw [map_add,map_add,iy,iz]
  | mul y z hy hz iy iz =>
    change lhs (⟨y,hy⟩ * ⟨z,hz⟩) = rhs (⟨y,hy⟩ * ⟨z,hz⟩)
    rw [map_mul,map_mul,iy,iz]
  | inv y hy iy =>
    change lhs (⟨y,hy⟩⁻¹) = rhs (⟨y,hy⟩⁻¹)
    rw [map_inv₀,map_inv₀,iy]

/-- The manuscript indexes the pullback by the lower-right entry. -/
def pullback (d : (ZMod N)ˣ) : x1FunctionField N ≃ₐ[ℚ] x1FunctionField N :=
  diamondAut N (d⁻¹ : (ZMod N)ˣ).val.val

theorem tower_pullback (d : (ZMod N)ˣ) {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 N)
    (bottomRight : ((γ 1 1 : ℤ) : ZMod N) = d) (x : x1FunctionField N) :
    (towerEmbedding N (pullback N d x)).val = modularSlash γ (towerEmbedding N x).val := by
  apply tower_diamondAut N (ZMod.val_coe_unit_coprime d⁻¹) hγ
  rw [ZMod.natCast_zmod_val]
  have det := P2MW.S_ModularCurve_exists_monoidHom_diamondAut_mem_xHFunctionField_iff.X1DiamondGalois.apply_zero_zero_mul_apply_one_one hγ
  rw [bottomRight] at det
  calc
    _ = (((γ 0 0 : ℤ) : ZMod N) * (d : ZMod N)) * (↑d⁻¹ : ZMod N) := by simp [mul_assoc]
    _ = _ := by rw [det,one_mul]

theorem pullback_one : pullback N 1 = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  apply (towerEmbedding N).injective
  apply Subtype.ext
  rw [tower_pullback N 1 (γ := 1) (one_mem _) (by simp),modularSlash_one]
  rfl

theorem pullback_mul (a b : (ZMod N)ˣ) (x : x1FunctionField N) :
    pullback N (a*b) x = pullback N a (pullback N b x) := by
  obtain ⟨cong,mul,_,_⟩ := diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar N
  let i := (a⁻¹ : (ZMod N)ˣ).val.val
  let j := (b⁻¹ : (ZMod N)ˣ).val.val
  have hi : i.Coprime N := ZMod.val_coe_unit_coprime _
  have hj : j.Coprime N := ZMod.val_coe_unit_coprime _
  have modEq : (((a*b)⁻¹ : (ZMod N)ˣ).val.val : ZMod N) = ((i*j : ℕ) : ZMod N) := by
    simp [i,j,mul_comm]
  change diamondAut N _ x = diamondAut N i (diamondAut N j x)
  rw [cong _ (i*j) (ZMod.val_coe_unit_coprime _) (hi.mul_left hj) modEq, mul i j hi hj]

theorem pullback_neg_one : pullback N (-1) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  apply (towerEmbedding N).injective
  apply Subtype.ext
  rw [tower_pullback N (-1) (γ := -1) (by simp [Gamma0_mem]) (by simp),modularSlash_negative_identity]
  rfl

/-- The diamond pullback factors through units modulo their common sign. -/
theorem pullback_neg (d : (ZMod N)ˣ) : pullback N (-d) = pullback N d := by
  apply AlgEquiv.ext
  intro x
  rw [← neg_one_mul d,pullback_mul,pullback_neg_one]
  rfl

end OggCES.J1.Diamond

