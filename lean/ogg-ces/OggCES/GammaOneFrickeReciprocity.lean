import OggCES.GammaOneFrickeDescent
import OggCES.GammaOneGeometricCusps
import Theorems.Thm_ModularCurve_XOneP_exists_algEquiv_map_j_eq_qExpand_and_coe_eq_atkinLehnerInvolutionFull_and_diamondConj_and_galoisConj_x1_mul
import Theorems.Thm_ModularCurve_exists_algEquiv_x1FunctionFieldBar_coe_eq_coeffMap_of_algEquiv_laurentBaseChange

/-! # Fricke reciprocity on the geometric function field of X₁(p) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup

local notation "C" => AlgebraicClosure ℚ
local notation "A" => SemilinearAut.ofAlgAut
variable (p : ℕ) [Fact p.Prime]

private def primeFrickeEquations (n p : ℕ) [NeZero p] (W : x1FunctionFieldBar n ≃ₐ[C] x1FunctionFieldBar n) : Prop :=
  (W (geometricJ n)).val = qExpand C p (jqModC C) ∧
  (∀ d : (ZMod p)ˣ, A W * A (diamondAutBar n d.val.val) =
    A (diamondAutBar n (d⁻¹).val.val) * A W) ∧
  (∀ (τ : GaloisGroup) (d : (ZMod p)ˣ),
    (∀ z : C, z^p=1 → τ z = z^d.val.val) →
    arithmeticGalois (x1FunctionField n) τ * A W =
      A W * A (diamondAutBar n d.val.val) * arithmeticGalois (x1FunctionField n) τ)

private theorem fricke_at_product :
    ∃ W : x1FunctionFieldBar (1*p) ≃ₐ[C] x1FunctionFieldBar (1*p), primeFrickeEquations (1*p) p W := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : NeZero (p:ℚ) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  let L := CyclotomicField p ℚ
  let : IsCyclotomicExtension {p} ℚ L := CyclotomicField.isCyclotomicExtension p ℚ
  let : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p} ℚ L
  let emb : L →ₐ[ℚ] C := IsAlgClosed.lift
  let : Algebra L C := emb.toRingHom.toAlgebra
  let : IsScalarTower ℚ L C := IsScalarTower.of_algebraMap_eq fun q ↦ (emb.commutes q).symm
  let F := x1FunctionField (1*p)
  let K := laurentBaseChange L F
  let inc := laurentDescent (algebraMap L C) F
  let j : K := ⟨coeffEmb L jq,coeffEmb_mem_laurentBaseChange L
    (show jq ∈ F from intFormRatiosC_subset ℚ _ (jqModC_mem_intFormRatiosC ℚ (Gamma1 (1*p))))⟩
  let ζ := IsCyclotomicExtension.zeta p ℚ L
  have hz : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
  obtain ⟨w,hj,_,hd,hs⟩ := XOneP.exists_algEquiv_map_j_eq_qExpand_and_coe_eq_atkinLehnerInvolutionFull_and_diamondConj_and_galoisConj_x1_mul
    p 1 (Fact.out : p.Prime).not_dvd_one L ζ hz K rfl j rfl
  obtain ⟨W,comm⟩ := exists_algEquiv_x1FunctionFieldBar_coe_eq_coeffMap_of_algEquiv_laurentBaseChange (1*p) L K rfl w
  have liftW (x : K) : W (inc x) = inc (w x) := Subtype.ext (comm (inc x) x rfl)
  let δ (b : ℕ) := baseChangeAut L (diamondAut (1*p) b)
  have liftD (b : ℕ) (x : K) : diamondAutBar (1*p) b (inc x) = inc (δ b x) := by
    change baseChangeAut C _ (inc x) = inc (baseChangeAut L _ x)
    rw [P2MW.S_ModularCurve_diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar.DiamAutLaws.baseChangeAut_eq_geomAut,
      P2MW.S_ModularCurve_diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar.DiamAutLaws.baseChangeAut_eq_geomAut]
    exact (laurentDescent_geomAut (algebraMap L C) F _ x).symm
  have localD (b : ℕ) (x y : K) (e : x.val = y.val) : (δ b x).val = (δ b y).val :=
    congrArg (fun t : K ↦ (δ b t).val) (Subtype.ext e)
  refine ⟨W,?_,?_,?_⟩
  · have incj : (geometricJ (1*p)).val = coeffMap (algebraMap L C) j.val := by
      change jqModC C = coeffMap (algebraMap L C) (coeffMap (algebraMap ℚ L) (jqModC ℚ))
      rw [coeffSemilinearAut.coeffMap_jqModC,coeffSemilinearAut.coeffMap_jqModC]
    have eqn := comm (geometricJ (1*p)) j incj
    rw [hj] at eqn
    change (W (geometricJ (1*p))).val = coeffMap (algebraMap L C)
      (coeffMap (algebraMap ℚ L) (qExpand ℚ p (jqModC ℚ))) at eqn
    rw [coeffSemilinearAut.coeffMap_qExpand,coeffSemilinearAut.coeffMap_qExpand,
      coeffSemilinearAut.coeffMap_jqModC,coeffSemilinearAut.coeffMap_jqModC] at eqn
    exact eqn
  · intro d
    let b := d.val.val
    let e := (d⁻¹).val.val
    have cop (u : (ZMod p)ˣ) : u.val.val.Coprime (1*p) := by simpa only [one_mul] using ZMod.val_coe_unit_coprime u
    have prod : (e:ZMod p)*(b:ZMod p)=1 := by
      simp only [e,b,ZMod.natCast_zmod_val]
      exact d.inv_mul
    apply geometric_fricke_diamond F w (δ b) (δ e) W _ _ liftW (liftD b) (liftD e)
    intro x
    have h := hd b e (cop d) (cop d⁻¹) (Subsingleton.elim _ _) prod (δ b) (δ e) (localD b) (localD e) (w x)
    rw [AlgEquiv.symm_apply_apply] at h
    exact Subtype.ext h
  · intro τ d exp
    let b := d.val.val
    let s := τ.restrictNormal L
    have res (z : L) : τ (algebraMap L C z) = algebraMap L C (s z) := (τ.restrictNormal_commutes L z).symm
    have zact : s ζ = ζ^b := by
      apply (algebraMap L C).injective
      rw [← res,map_pow]
      exact exp _ ((hz.map_of_injective (algebraMap L C).injective).pow_eq_one)
    have cop := ZMod.val_coe_unit_coprime d
    apply geometric_fricke_twist F τ s res w (δ b) W _ liftW (liftD b)
    intro x
    let S := arithmeticRingAut F s
    have h := hs s b cop zact b (by simpa only [one_mul] using cop) (Subsingleton.elim _ _) rfl
      S (fun _ ↦ rfl) (δ b) (localD b) (S x)
    rw [RingEquiv.symm_apply_apply] at h
    exact Subtype.ext h

/-- The same geometric Fricke map sends j to j(qᵖ), inverts the diamonds, and
has Galois twist prescribed by the cyclotomic action on the p-th roots of unity. -/
theorem exists_fricke_reciprocity :
    ∃ W : x1FunctionFieldBar p ≃ₐ[C] x1FunctionFieldBar p,
      (W (geometricJ p)).val = qExpand C p (jqModC C) ∧
      (∀ d : (ZMod p)ˣ, A W * Diamond.pointAction p d = Diamond.pointAction p d⁻¹ * A W) ∧
      (∀ (τ : GaloisGroup) (d : (ZMod p)ˣ), (∀ z : C, z^p=1 → τ z = z^d.val.val) →
        arithmeticGalois (x1FunctionField p) τ * A W =
          A W * Diamond.pointAction p d * arithmeticGalois (x1FunctionField p) τ) := by
  let Has (n : ℕ) := ∃ W : x1FunctionFieldBar n ≃ₐ[C] x1FunctionFieldBar n, primeFrickeEquations n p W
  obtain ⟨W,hj,hd,hτ⟩ := (congrArg Has (Nat.one_mul p)).mp (fricke_at_product p)
  exact ⟨W,hj,fun d ↦ by simpa only [Diamond.pointAction_eq_upstream] using hd d,
    fun τ d h ↦ by simpa only [Diamond.pointAction_eq_upstream] using hτ τ d h⟩

end OggCES.J1.Cuspidal

