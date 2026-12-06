import OggCES.GammaOneFrickeReciprocity
import OggCES.GammaOneDiamondAction
import Theorems.Thm_ModularCurve_order_qExpand

/-! # The cyclotomic orbit of the Fricke cusp of X₁(p) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve IsCyclotomicExtension

local notation "C" => AlgebraicClosure ℚ

/-- Every unit modulo n occurs as the action of an absolute Galois element on
all n-th roots of unity in the chosen algebraic closure. -/
theorem cyclotomic_power_lift {n : ℕ} [NeZero n] (d : (ZMod n)ˣ) :
    ∃ τ : GaloisGroup, ∀ z : C, z^n=1 → τ z = z^d.val.val := by
  let L := CyclotomicField n ℚ
  let : NeZero (n:ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
  let : IsCyclotomicExtension {n} ℚ L := CyclotomicField.isCyclotomicExtension n ℚ
  let i : L →ₐ[ℚ] C := IsAlgClosed.lift
  let : Algebra L C := i.toRingHom.toAlgebra
  let : IsScalarTower ℚ L C := IsScalarTower.of_algebraMap_eq fun q ↦ (i.commutes q).symm
  let e := autEquivPow L (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  let s := e.symm d
  let τ := s.liftNormal C
  refine ⟨τ,fun z hz ↦ ?_⟩
  let ζ := zeta n ℚ L
  have root : IsPrimitiveRoot ζ n := zeta_spec n ℚ L
  have k : root.autToPow ℚ s = d := e.apply_symm_apply d
  have image := root.autToPow_spec ℚ s
  rw [k] at image
  let j := algebraMap L C
  obtain ⟨a,_,rfl⟩ := (root.map_of_injective j.injective).eq_pow_of_pow_eq_one hz
  have action : τ (j ζ) = (j ζ)^d.val.val := by
    change s.liftNormal C (algebraMap L C ζ) = _
    rw [AlgEquiv.liftNormal_commutes,← image,map_pow]
  rw [map_pow,action,pow_right_comm]

variable (p : ℕ) [Fact p.Prime]
local notation "E" => x1FunctionFieldBar p
local notation "F" => x1FunctionField p

/-- Choose the Fricke map with the three equations of geometric reciprocity. -/
def primeFricke : E ≃ₐ[C] E := (exists_fricke_reciprocity p).choose
local notation "W" => SemilinearAut.ofAlgAut (primeFricke p)

/-- The inverse Fricke image of the rational cusp at infinity. -/
def primeFrickeCusp : GeometricPlace p := W⁻¹ • infinityPlace p

/-- The inverse Fricke image of a rational diamond translate of infinity. -/
def primeCyclotomicCusp (d : (ZMod p)ˣ) : GeometricPlace p :=
  W⁻¹ • (Diamond.pointAction p d • infinityPlace p)

theorem primeFrickeCusp_order : (primeFrickeCusp p).ord (geometricJ p) = -(p:ℤ) := by
  have e := SemilinearAut.ord_smul W (primeFrickeCusp p) (geometricJ p)
  change (W • (W⁻¹ • infinityPlace p)).ord (W • geometricJ p) = (primeFrickeCusp p).ord (geometricJ p) at e
  rw [smul_inv_smul] at e
  rw [← e,SemilinearAut.ofAlgAut_smul,infinity_order,
    show (primeFricke p (geometricJ p)).val = qExpand C p (jqModC C) from (exists_fricke_reciprocity p).choose_spec.1,
    order_qExpand,order_jqModC,mul_neg_one]

theorem primeCyclotomicCusp_diamond (d : (ZMod p)ˣ) :
    primeCyclotomicCusp p d = Diamond.pointAction p d⁻¹ • primeFrickeCusp p := by
  have law := (exists_fricke_reciprocity p).choose_spec.2.1 d⁻¹
  change W * Diamond.pointAction p d⁻¹ = Diamond.pointAction p (d⁻¹)⁻¹ * W at law
  rw [inv_inv] at law
  apply MulAction.injective W
  change W • (W⁻¹ • (Diamond.pointAction p d • infinityPlace p)) =
    W • (Diamond.pointAction p d⁻¹ • (W⁻¹ • infinityPlace p))
  rw [smul_inv_smul,← mul_smul,law,mul_smul,smul_inv_smul]

theorem primeCyclotomicCusp_order (d : (ZMod p)ˣ) :
    (primeCyclotomicCusp p d).ord (geometricJ p) = -(p:ℤ) := by
  rw [primeCyclotomicCusp_diamond,Diamond.order_j,primeFrickeCusp_order]

/-- Arithmetic reciprocity at the actual cusp W⁻¹∞. The cyclotomic exponent d
acts on it as the inverse diamond, in the lower-right-entry convention. -/
theorem primeFrickeCusp_galois (τ : GaloisGroup) (d : (ZMod p)ˣ)
    (exp : ∀ z : C, z^p=1 → τ z = z^d.val.val) :
    arithmeticGalois F τ • primeFrickeCusp p = primeCyclotomicCusp p d := by
  let G := arithmeticGalois F τ
  let D := Diamond.pointAction p d
  have law : G * W = W * D * G := (exists_fricke_reciprocity p).choose_spec.2.2 τ d exp
  have eqn := congrArg (fun g : SemilinearAut C E ↦ g • primeFrickeCusp p) law
  have base : W • primeFrickeCusp p = infinityPlace p := smul_inv_smul _ _
  change (G*W) • primeFrickeCusp p = (W*D*G) • primeFrickeCusp p at eqn
  simp only [mul_smul,base,show G • infinityPlace p = infinityPlace p from infinity_fixed p τ] at eqn
  have fix : D • (G • primeFrickeCusp p) = primeFrickeCusp p :=
    MulAction.injective W (eqn.symm.trans base.symm)
  calc
    G • primeFrickeCusp p = D⁻¹ • (D • (G • primeFrickeCusp p)) := (inv_smul_smul _ _).symm
    _ = D⁻¹ • primeFrickeCusp p := congrArg (D⁻¹ • ·) fix
    _ = primeCyclotomicCusp p d := by rw [primeCyclotomicCusp_diamond,Diamond.pointAction_inv]

theorem primeCyclotomicCusp_reached (d : (ZMod p)ˣ) :
    ∃ τ : GaloisGroup, arithmeticGalois F τ • primeFrickeCusp p = primeCyclotomicCusp p d := by
  obtain ⟨τ,e⟩ := cyclotomic_power_lift d
  exact ⟨τ,primeFrickeCusp_galois p τ d e⟩

end OggCES.J1.Cuspidal

