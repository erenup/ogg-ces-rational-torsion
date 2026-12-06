import OggCES.CDTOddRootFieldEquation
import OggCES.CDTKummerTraceWeights
import OggCES.TranslatedIntegerCDT

/-! The actual translated and ordinary analytic roots satisfy the two
congruence-field equations from the elementary abelian Ihara assertion. -/

section
noncomputable section
namespace OggCES.J0.PadicDisc
open CDT.WeakFields Filter Function PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceFourier CongruenceSubgroup
open scoped Topology Manifold MatrixGroups NumberField Polynomial
set_option maxHeartbeats 2500000

theorem shift_preserves {k : ℤ} {f : ℍ→ℂ} (cong : f∈congruence k) {r : ℕ} (hr : 0<r) (a : ℕ) :
    shiftBy r a f∈congruence k := by
  induction a with
  | zero => simpa only [show shiftBy r 0 f=f by funext z; simp [shiftBy]] using cong
  | succ a ih => rw [shiftBy_succ]; exact RationalTranslation.congruence_translate hr ih

def shiftedTraceCriterion {ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (ihara : RadicalIhara ℓ) (P : ℤ[X]) :
    IntegralTraceCriterion ((P.natDegree:ℤ)*12+(P.natDegree:ℤ)*12) where
  space := monodromyAtWeight ℓ (2*(P.natDegree:ℤ))
  criterion Γ fi w hw f wf h hh a ok ex := by
    have eqn : (P.natDegree:ℤ)*12+(P.natDegree:ℤ)*12=12*(2*P.natDegree) := by ring
    rw [eqn] at wf ⊢
    exact congruence_of_monodromyAtWeight large ihara _ fi hw wf hh a ex ok

theorem clearing_in_radical_space {ℓ : ℕ} (pos : 0<ℓ) {F : ℂ→ℂ} (R : CuspRoot ℓ F)
    (base : (fun z : ℍ ↦ F z)∈congruence 0) (P : ℤ[X]) {H : ℂ→ℂ} (hol : AnalyticOnNhd ℂ H {z | 0<z.im})
    (prod : ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root) :
    (fun z : ℍ ↦ H z)^ℓ ∈ congruence ((ℓ:ℤ)*((P.natDegree:ℤ)*12)) := by
  let d := PoleClearing.clearingForm P
  have fix : (d : ℍ→ℂ) ∈ congruence ((P.natDegree:ℤ)*12) :=
    ⟨1,one_pos,fun g _ ↦ d.slash_action_eq' _ (by simp)⟩
  apply R.clearing_power_congruent pos base fix
    (fun w ↦ (hol w w.im_pos).differentiableAt.mdifferentiableAt.comp w (mdifferentiable_coe w))
  intro w
  filter_upwards [prod w,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos)] with u e hu
  simpa only [comp_apply,ofComplex_apply_of_im_pos hu] using e

def rootFourierCriteria_of_radicalIhara {ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (ihara : RadicalIhara ℓ) :
    RootFourierCriteria ℓ where
  single := radicalClearingCriterion ℓ (radical_integer_all_weights large ihara)
  traces := shiftedTraceCriterion large ihara
  single_mem R base P H hol prod := clearing_in_radical_space (Fact.out : ℓ.Prime).pos R base P hol prod
  shift_mem {r} hr {F} R base P H J hH hJ eH eJ a := by
    let pos := (Fact.out : ℓ.Prime).pos
    have inv : (fun z : ℍ ↦ F⁻¹ z) ∈ congruence 0 := by
      obtain ⟨M,hM,fix⟩ := base
      refine ⟨M,hM,fun g hg ↦ funext fun z ↦ ?_⟩
      simpa [SL_slash_apply] using congrArg Inv.inv (congrFun (fix g hg) z)
    have ordinary := clearing_in_radical_space pos R base P hH eH
    have inverse := clearing_in_radical_space pos R.inverse inv P hJ eJ
    have shift := shift_preserves ordinary hr a
    let H' : ℍ→ℂ := fun z ↦ H z
    let J' : ℍ→ℂ := fun z ↦ J z
    have e : (shiftBy r a H')^ℓ = shiftBy r a (H'^ℓ) := by funext z; simp [shiftBy,Pi.pow_apply]
    have shifted : (shiftBy r a H')^ℓ∈congruence ((ℓ:ℤ)*((P.natDegree:ℤ)*12)) := e ▸ shift
    obtain ⟨_,_,_,_,wf⟩ := weak_shifted_products hr R (PoleClearing.clearingForm P) hH hJ eH eJ a
    apply monodromyAtWeight_of_radical pos wf.1
    rw [mul_pow]
    convert mul_congruence shifted inverse using 1
    congr 1
    ring

theorem plane_field_equations_of_radicalIhara {N ℓ r : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (ihara : RadicalIhara ℓ)
    (hn : 0<N) (hr : 0<r) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      (∃ A B : ℂ[X][X], ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F)),
        (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 → R.fieldEquation) ∧
        ((∀ j > 0, ¬r ∣ j → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) j=0) → T.fieldEquation) :=
  plane_field_equations_of_criteria (rootFourierCriteria_of_radicalIhara large ihara) hn hr x nx divisor

end OggCES.J0.PadicDisc
