import OggCES.GammaOneHeckeTheta
import OggCES.GammaOneHeckeEquivariance

/-! # Equivariance and finite local dependence of the divisor of the Hecke quotient -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodHecke

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "α" => heckeAlphaOneBar C N r
local notation "β" => heckeBetaOneBar C N r

/-- The order of the two factors in the transpose may be interchanged on any divisor. -/
theorem theta_transpose (good : r.Coprime N) (D : Divisor C E) :
    let t := (Diamond.pointAction N (ZMod.unitOfCoprime r good))⁻¹
    theta good D = t • onGeometricDivisors N r D - D - r • (t • D) := by
  rw [theta_apply,divisor_inverse_diamond]

private theorem theta_natural (good : r.Coprime N) (a : SemilinearAut C E)
    (comm : Commute (Diamond.pointAction N (ZMod.unitOfCoprime r good)) a)
    (equiv : ∀ D : Divisor C E, onGeometricDivisors N r (a • D) = a • onGeometricDivisors N r D)
    (D : Divisor C E) : theta good (a • D) = a • theta good D := by
  let t := Diamond.pointAction N (ZMod.unitOfCoprime r good)
  have h : t⁻¹ • (a • D) = a • (t⁻¹ • D) := by
    rw [← mul_smul,comm.inv_left.eq,mul_smul]
  change onGeometricDivisors N r (t⁻¹ • (a • D)) - a • D - r • (t⁻¹ • (a • D)) =
    a • (onGeometricDivisors N r (t⁻¹ • D) - D - r • (t⁻¹ • D))
  rw [h,equiv,smul_sub,smul_sub,smul_comm a r]

theorem theta_diamond (good : r.Coprime N) (d : (ZMod N)ˣ) (D : Divisor C E) :
    theta good (Diamond.pointAction N d • D) = Diamond.pointAction N d • theta good D :=
  theta_natural good _ (diamond_commute _ _) (divisor_diamond d) D

theorem theta_galois (good : r.Coprime N) (σ : GaloisGroup) (D : Divisor C E) :
    theta good (arithmeticGalois (x1FunctionField N) σ • D) =
      arithmeticGalois (x1FunctionField N) σ • theta good D :=
  theta_natural good _ (Diamond.galois_commutes N σ _).symm (divisor_galois σ) D

/-- A coefficient of Θ depends only on the two visible places and the β-images of the finite α-fiber. -/
theorem theta_finite_dependence (good : r.Coprime N) (v : GeometricPlace N) :
    ∃ S : Finset (GeometricPlace N), ∀ D : Divisor C E,
      (∀ w ∈ S, D w = 0) → theta good D v = 0 := by
  classical
  have h : HeckeInputsOneAlong C N r := (heckeDiamondInputsAll N).1 ⟨r,Fact.out⟩
  have ha : (heckeAlphaOneBar C N r).toRingHom.IsIntegral := h.2.1
  have hb : (heckeBetaOneBar C N r).toRingHom.IsIntegral := h.2.2.1
  let : HasPrincipalDivisors C ↥(mixedField N r) := h.2.2.2.1
  let t := Diamond.pointAction N (ZMod.unitOfCoprime r good)
  let places := (Place.fiberAlong α ha v).image (fun w ↦ t • w.restrictAlong β hb)
  refine ⟨insert v (insert (t • v) places),?_⟩
  intro D vanish
  have zv := vanish v (Finset.mem_insert_self _ _)
  have zt := vanish (t • v) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  let B := Divisor.pullbackAlong β hb (t⁻¹ • D)
  have fiber_zero (w : Place C (mixedField N r)) (above : w.restrictAlong α ha = v) : B w = 0 := by
    have mem : t • w.restrictAlong β hb ∈ places :=
      Finset.mem_image_of_mem _ (Place.mem_fiberAlong.mpr above)
    have z := vanish _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem))
    change Divisor.pullbackAlong β hb (t⁻¹ • D) w = 0
    rw [Divisor.pullbackAlong_apply,SemilinearAut.divisor_smul_apply,inv_inv,z,mul_zero]
  have push : onGeometricDivisors N r (t⁻¹ • D) v = 0 := by
    let := algebraAlong α
    let := isScalarTower_along α
    let := isIntegral_along α ha
    change Divisor.pushforward (↥E) B v = 0
    rw [Divisor.pushforward_apply]
    apply Finset.sum_eq_zero
    intro w _
    split_ifs with above
    · rw [fiber_zero w above,zero_mul]
    · rfl
  change (onGeometricDivisors N r (t⁻¹ • D) - D - r • (t⁻¹ • D)) v = 0
  rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,push,zv,SemilinearAut.divisor_smul_apply,inv_inv,zt,nsmul_zero,sub_self,sub_zero]

end OggCES.J1.HeckeRelation

