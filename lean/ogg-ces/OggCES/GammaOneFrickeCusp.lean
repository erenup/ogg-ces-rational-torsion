import OggCES.GammaOneGeometricCusps
import OggCES.GammaOneDiamondOrders
import Theorems.Thm_ModularCurve_XOneP_exists_algEquiv_map_j_eq_qExpand_and_coe_eq_atkinLehnerInvolutionFull_and_diamondConj_and_galoisConj_x1_mul
import Theorems.Thm_ModularCurve_exists_algEquiv_x1FunctionFieldBar_coe_eq_coeffMap_of_algEquiv_laurentBaseChange
import Theorems.Thm_ModularCurve_order_qExpand

/-! # A Fricke cusp of pole width p in the arithmetic Fourier model of X₁(p) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup

local notation "C" => AlgebraicClosure ℚ
variable (p : ℕ) [Fact p.Prime]

/-- Over the algebraic closure, the prime-level Fricke map takes the geometric modular
coordinate to j(qᵖ). It is first obtained over the p-th cyclotomic field. -/
theorem exists_fricke_geometricCoordinate :
    ∃ W : x1FunctionFieldBar p ≃ₐ[C] x1FunctionFieldBar p,
      (W (geometricJ p)).val = qExpand C p (jqModC C) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : NeZero (p:ℚ) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  let L := CyclotomicField p ℚ
  let : IsCyclotomicExtension {p} ℚ L := CyclotomicField.isCyclotomicExtension p ℚ
  let emb : L →ₐ[ℚ] C := IsAlgClosed.lift
  let : Algebra L C := emb.toRingHom.toAlgebra
  let F := x1FunctionField (1*p)
  let K := laurentBaseChange L F
  let j : K := ⟨coeffEmb L jq,coeffEmb_mem_laurentBaseChange L
    (show jq ∈ F from intFormRatiosC_subset ℚ _ (jqModC_mem_intFormRatiosC ℚ (Gamma1 (1*p))))⟩
  let ζ := IsCyclotomicExtension.zeta p ℚ L
  have hz : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
  obtain ⟨σ,hj,_,_,_⟩ := XOneP.exists_algEquiv_map_j_eq_qExpand_and_coe_eq_atkinLehnerInvolutionFull_and_diamondConj_and_galoisConj_x1_mul
    p 1 (Fact.out : p.Prime).not_dvd_one L ζ hz K rfl j rfl
  obtain ⟨W,comm⟩ := exists_algEquiv_x1FunctionFieldBar_coe_eq_coeffMap_of_algEquiv_laurentBaseChange (1*p) L K rfl σ
  have incj : (geometricJ (1*p)).val = coeffMap (algebraMap L C) j.val := by
    change jqModC C = coeffMap (algebraMap L C) (coeffMap (algebraMap ℚ L) (jqModC ℚ))
    rw [coeffSemilinearAut.coeffMap_jqModC,coeffSemilinearAut.coeffMap_jqModC]
  have val := comm (geometricJ (1*p)) j incj
  rw [hj] at val
  change (W (geometricJ (1*p))).val = coeffMap (algebraMap L C)
    (coeffMap (algebraMap ℚ L) (qExpand ℚ p (jqModC ℚ))) at val
  rw [coeffSemilinearAut.coeffMap_qExpand,coeffSemilinearAut.coeffMap_qExpand,
    coeffSemilinearAut.coeffMap_jqModC,coeffSemilinearAut.coeffMap_jqModC] at val
  have witness : ∃ W : x1FunctionFieldBar (1*p) ≃ₐ[C] x1FunctionFieldBar (1*p),
      (W (geometricJ (1*p))).val = qExpand C p (jqModC C) := ⟨W,val⟩
  let HasFricke (n : ℕ) := ∃ W : x1FunctionFieldBar n ≃ₐ[C] x1FunctionFieldBar n,
    (W (geometricJ n)).val = qExpand C p (jqModC C)
  exact (congrArg HasFricke (Nat.one_mul p)).mp witness

/-- A genuine geometric cusp outside the rational diamond orbit.
Its j-pole order is p, whereas the translates of infinity all have order one. -/
theorem exists_width_prime_cusp [NeZero p] :
    ∃ w : GeometricPlace p, w.ord (geometricJ p) = -(p:ℤ) ∧
      ∀ d : (ZMod p)ˣ, w ≠ Diamond.pointAction p d • infinityPlace p := by
  obtain ⟨W,hW⟩ := exists_fricke_geometricCoordinate p
  let a := SemilinearAut.ofAlgAut W
  let w := a⁻¹ • infinityPlace p
  have ord : w.ord (geometricJ p) = -(p:ℤ) := by
    have e := SemilinearAut.ord_smul a w (geometricJ p)
    change (a • (a⁻¹ • infinityPlace p)).ord (a • geometricJ p) = w.ord (geometricJ p) at e
    rw [smul_inv_smul] at e
    rw [← e,show a • geometricJ p = W (geometricJ p) from SemilinearAut.ofAlgAut_smul _ _,infinity_order,hW,
      order_qExpand,order_jqModC,mul_neg_one]
  refine ⟨w,ord,?_⟩
  intro d he
  rw [he,Diamond.order_j,infinity_order_j] at ord
  have := (Fact.out : p.Prime).two_le
  omega

end OggCES.J1.Cuspidal

