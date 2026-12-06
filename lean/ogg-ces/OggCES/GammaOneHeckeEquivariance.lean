import OggCES.GammaOneGeometricHeckeNorm
import Definitions.Def_ModularCurve_CoeffSemilinearAut
import Theorems.Thm_ModularCurve_exists_algEquiv_intertwinesAlong_diamondAutBar
import Theorems.Thm_AlgebraicCurve_SemilinearAut_pullbackAlong_smul
import Theorems.Thm_AlgebraicCurve_SemilinearAut_pushforwardAlong_smul

/-! # Diamond and Galois equivariance of the good correspondence on geometric divisors -/

noncomputable section
namespace OggCES.J1.GoodHecke

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "F" => x1FunctionField N
local notation "α" => heckeAlphaOneBar C N r
local notation "β" => heckeBetaOneBar C N r

private theorem natural (g : SemilinearAut C E) (g' : SemilinearAut C (mixedField N r))
    (ha : SemilinearAut.IntertwinesAlong (heckeAlphaOneBar C N r).toRingHom g g')
    (hb : SemilinearAut.IntertwinesAlong (heckeBetaOneBar C N r).toRingHom g g') (D : Divisor C E) :
    onGeometricDivisors N r (g • D) = g • onGeometricDivisors N r D := by
  have h : HeckeInputsOneAlong C N r := (heckeDiamondInputsAll N).1 ⟨r,Fact.out⟩
  let : HasPrincipalDivisors C ↥(mixedField N r) := h.2.2.2.1
  have hi : (heckeAlphaOneBar C N r).toRingHom.IsIntegral := h.2.1
  have hj : (heckeBetaOneBar C N r).toRingHom.IsIntegral := h.2.2.1
  exact (congrArg (Divisor.pushforwardAlong α hi) (SemilinearAut.pullbackAlong_smul β hj hb D)).trans
    (SemilinearAut.pushforwardAlong_smul α hi ha _)

/-- The push-pull correspondence commutes with the lower-right diamond map
on every divisor, before passing to classes in the Jacobian. -/
theorem divisor_diamond (d : (ZMod N)ˣ) (D : Divisor C E) :
    onGeometricDivisors N r (Diamond.pointAction N d • D) =
      Diamond.pointAction N d • onGeometricDivisors N r D := by
  obtain ⟨τ,ha,hb⟩ := exists_algEquiv_intertwinesAlong_diamondAutBar N r d.val.val
  rw [Diamond.pointAction_eq_upstream]
  exact natural _ (SemilinearAut.ofAlgAut τ) ha hb D

theorem divisor_inverse_diamond (d : (ZMod N)ˣ) (D : Divisor C E) :
    onGeometricDivisors N r ((Diamond.pointAction N d)⁻¹ • D) =
      (Diamond.pointAction N d)⁻¹ • onGeometricDivisors N r D := by
  let a := Diamond.pointAction N d
  have h := divisor_diamond (r := r) d (a⁻¹ • D)
  change onGeometricDivisors N r (a • (a⁻¹ • D)) = a • onGeometricDivisors N r (a⁻¹ • D) at h
  rw [smul_inv_smul] at h
  change _ = a⁻¹ • onGeometricDivisors N r D
  rw [h,inv_smul_smul]

set_option maxHeartbeats 1400000 in
/-- The actual divisor operation is defined over ℚ. -/
theorem divisor_galois (σ : GaloisGroup) (D : Divisor C E) :
    onGeometricDivisors N r (arithmeticGalois F σ • D) =
      arithmeticGalois F σ • onGeometricDivisors N r D := by
  let τ := arithmeticGalois (x1x0FunctionFieldC ℚ N (N*r)) σ
  apply natural _ τ
  · intro x
    apply Subtype.ext
    change ((τ • (α x) : mixedField N r) : LaurentSeries C) =
      ((α (arithmeticGalois F σ • x) : mixedField N r) : LaurentSeries C)
    rw [show τ = _ from rfl,coe_arithmeticGalois_smul,coe_heckeAlphaOneBar,coe_heckeAlphaOneBar,coe_arithmeticGalois_smul]
  · intro x
    apply Subtype.ext
    change ((τ • (β x) : mixedField N r) : LaurentSeries C) =
      ((β (arithmeticGalois F σ • x) : mixedField N r) : LaurentSeries C)
    rw [show τ = _ from rfl,coe_arithmeticGalois_smul,coe_heckeBetaOneBar N r (Dilation.prime_beta_defined N r),
      coe_heckeBetaOneBar N r (Dilation.prime_beta_defined N r),coe_arithmeticGalois_smul]
    exact coeffSemilinearAut.coeffMap_qExpand _ _ _

/-- The exact orientation of Lemma hecke1(a) in the manuscript, including at cusps. -/
theorem transpose_on_principal (good : r.Coprime N) {f : F} (hf : f ≠ 0) (D : Divisor C E)
    (ord : ∀ v : GeometricPlace N, D v = v.ord (rationalFunctionHom F f)) (v : GeometricPlace N) :
    ((Diamond.pointAction N (ZMod.unitOfCoprime r good))⁻¹ • onGeometricDivisors N r D) v =
      v.ord (rationalFunctionHom F (onFunctions good f)) := by
  rw [← divisor_inverse_diamond]
  exact onFunctions_divisor good hf D ord v

theorem diamond_commute (a b : (ZMod N)ˣ) :
    Commute (Diamond.pointAction N a) (Diamond.pointAction N b) := by
  rw [Diamond.pointAction_eq_upstream,Diamond.pointAction_eq_upstream]
  apply Commute.map
  change diamondAutBar N a.val.val * diamondAutBar N b.val.val =
    diamondAutBar N b.val.val * diamondAutBar N a.val.val
  ext x : 1
  have law := (diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar N).2.2.2.2.2.1
  change diamondAutBar N a.val.val (diamondAutBar N b.val.val x) =
    diamondAutBar N b.val.val (diamondAutBar N a.val.val x)
  rw [← law _ _ (ZMod.val_coe_unit_coprime a) (ZMod.val_coe_unit_coprime b),
    ← law _ _ (ZMod.val_coe_unit_coprime b) (ZMod.val_coe_unit_coprime a),Nat.mul_comm]

end OggCES.J1.GoodHecke

