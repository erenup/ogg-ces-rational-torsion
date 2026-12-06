import OggCES.GammaOneDiamondOrders
import Definitions.Def_ModularCurve_LaurentDescent

/-! # Transporting cyclotomic Fricke conjugation to geometric modular functions -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve

local notation "C" => AlgebraicClosure ℚ
variable (F : IntermediateField ℚ (LaurentSeries ℚ))

/-- The action on the constants and on the rational Fourier functions determines
a semilinear automorphism after geometric base change. -/
theorem geometric_aut_ext (g h : SemilinearAut C (laurentBaseChange C F))
    (base : SemilinearAut.baseAut g = SemilinearAut.baseAut h)
    (rat : ∀ f : F, g • rationalFunctionHom F f = h • rationalFunctionHom F f) : g = h := by
  apply Subtype.ext
  apply Prod.ext _ base
  apply RingEquiv.ext
  intro x
  change g • x = h • x
  obtain ⟨t,rfl⟩ := (baseChangeEquiv C F).surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero,smul_zero]
  | tmul c f =>
    rw [baseChangeEquiv_tmul,smul_mul',smul_mul',SemilinearAut.smul_algebraMap,
      SemilinearAut.smul_algebraMap,base]
    exact congrArg (_ * ·) (rat f)
  | add a b ha hb =>
    have sum : baseChangeEquiv C F (a+b) = baseChangeEquiv C F a + baseChangeEquiv C F b :=
      (baseChangeEquiv C F).toRingEquiv.map_add a b
    rw [sum,smul_add,smul_add,ha,hb]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L C]
local notation "E" => laurentBaseChange C F
local notation "K" => laurentBaseChange L F
local notation "inc" => laurentDescent (algebraMap L C) F

/-- An absolute Galois element and its restriction act compatibly on Fourier
series with coefficients in the field of definition. -/
theorem galois_smul_descent (τ : GaloisGroup) (s : L ≃ₐ[ℚ] L)
    (restricts : ∀ a, τ (algebraMap L C a) = algebraMap L C (s a)) (x : K) :
    arithmeticGalois F τ • inc x = inc (arithmeticRingAut F s x) := by
  apply Subtype.ext
  rw [coe_arithmeticGalois_smul,coe_laurentDescent_apply,coe_laurentDescent_apply,
    coe_arithmeticRingAut_apply,coeffMap_coeffMap,coeffMap_coeffMap]
  exact coeffMap_congr (RingHom.ext restricts) _

/-- If the conjugate of the Fricke operator over L is its composition with D,
the same equation holds on the entire geometric function field. -/
theorem geometric_fricke_twist (τ : GaloisGroup) (s : L ≃ₐ[ℚ] L)
    (restricts : ∀ a, τ (algebraMap L C a) = algebraMap L C (s a))
    (w d : K ≃ₐ[L] K) (W D : E ≃ₐ[C] E)
    (liftW : ∀ x : K, W (inc x) = inc (w x))
    (liftD : ∀ x : K, D (inc x) = inc (d x))
    (twist : ∀ x : K, arithmeticRingAut F s (w x) = w (d (arithmeticRingAut F s x))) :
    arithmeticGalois F τ * SemilinearAut.ofAlgAut W =
      SemilinearAut.ofAlgAut W * SemilinearAut.ofAlgAut D * arithmeticGalois F τ := by
  apply geometric_aut_ext F
  · simp only [SemilinearAut.baseAut_mul,SemilinearAut.baseAut_ofAlgAut,one_mul,mul_one]
  · intro f
    let y : K := ⟨coeffEmb L f,coeffEmb_mem_laurentBaseChange L f.property⟩
    have incY : inc y = rationalFunctionHom F f :=
      laurentDescent_coeffEmb (algebraMap L C) F f.property
    simp only [← incY,mul_smul,SemilinearAut.ofAlgAut_smul,liftW,liftD,
      galois_smul_descent F τ s restricts,twist]

/-- Conjugation by the Fricke operator inverts the diamond operator after
extension of the constants whenever it does over the field of definition. -/
theorem geometric_fricke_diamond (w d e : K ≃ₐ[L] K) (W D B : E ≃ₐ[C] E)
    (liftW : ∀ x : K, W (inc x) = inc (w x))
    (liftD : ∀ x : K, D (inc x) = inc (d x))
    (liftB : ∀ x : K, B (inc x) = inc (e x))
    (conj : ∀ x : K, w (d x) = e (w x)) :
    SemilinearAut.ofAlgAut W * SemilinearAut.ofAlgAut D =
      SemilinearAut.ofAlgAut B * SemilinearAut.ofAlgAut W := by
  apply geometric_aut_ext F
  · simp only [SemilinearAut.baseAut_mul,SemilinearAut.baseAut_ofAlgAut]
  · intro f
    let y : K := ⟨coeffEmb L f,coeffEmb_mem_laurentBaseChange L f.property⟩
    have incY : inc y = rationalFunctionHom F f :=
      laurentDescent_coeffEmb (algebraMap L C) F f.property
    simp only [← incY,mul_smul,SemilinearAut.ofAlgAut_smul,liftW,liftD,liftB,conj]

end OggCES.J1.Cuspidal

