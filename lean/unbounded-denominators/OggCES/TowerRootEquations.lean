module

public import OggCES.TranslatedIntegerCDT
public import OggCES.CyclotomicTranslations

/-! The ordinary root and the root of the translation quotient in the
same rational-exponent congruence tower, even at different cusp widths. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

def intoTower {w : ℕ} (hw : 0 < w) : fieldAtWidth w →+* tower :=
  ((embedAt hw).comp (fieldAtWidth w).subtype).codRestrict tower fun x ↦
    mem_tower.mpr ⟨⟨w,hw⟩,x.val,x.property,rfl⟩

theorem intoTower_injective {w : ℕ} (hw : 0 < w) : Function.Injective (intoTower hw) :=
  (intoTower hw).injective

end OggCES.J0.CongruenceFourier

namespace OggCES.J0.PadicDisc
open UpperHalfPlane CongruenceFourier TraceCongruence

def CuspRoot.towerEquation {n : ℕ} {f : ℂ → ℂ} (R : CuspRoot n f) : Prop :=
  IsCongruenceMeromorphicFunction (fun z : ℍ ↦ R.root z) ∧
    ∃ X A : tower, X^n = A ∧ ∃ x a : Laurent,
      embedAt R.width_pos x = X.val ∧ embedAt R.width_pos a = A.val ∧
      Represents R.width (fun z : ℍ ↦ R.root z) x ∧ RepresentsGerms R.width f a

theorem CuspRoot.towerEquation_of_fieldEquation {n : ℕ} {f : ℂ → ℂ}
    (R : CuspRoot n f) (h : R.fieldEquation) : R.towerEquation := by
  obtain ⟨modular,x,a,rep,germ,pow⟩ := h
  exact ⟨modular,intoTower R.width_pos x,intoTower R.width_pos a,
    (map_pow _ _ _).symm.trans (congrArg (intoTower R.width_pos) pow),x.val,a.val,rfl,rfl,rep,germ⟩

theorem tower_equations_of_integerCDT (cdt : IntegerCDT)
    {N ℓ r : ℕ} [Fact ℓ.Prime] (hn : 0 < N) (hr : 0 < r)
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
        (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 → R.towerEquation) ∧
        ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0) → T.towerEquation) := by
  obtain ⟨F,mer,val,R,T,ordinary,shift⟩ := field_equations_of_integerCDT cdt hn hr x nx divisor
  exact ⟨F,mer,val,R,T,fun h ↦ R.towerEquation_of_fieldEquation (ordinary h),
    fun h ↦ T.towerEquation_of_fieldEquation (shift h)⟩

end OggCES.J0.PadicDisc
