import OggCES.GammaOneCuspFourierPeriod
import OggCES.GammaOneFourierCuspEquivalence
import OggCES.GammaOneCuspGaloisOrbits

/-! # Rational geometric cusps of X₁(N) away from two and three -/

noncomputable section
namespace OggCES.J1.Cuspidal

open ModularCurve CongruenceSubgroup ModularGroup OggCES.J0 CongruenceFourier
open scoped MatrixGroups
variable {N : ℕ} [NeZero N]

/-- The signed lower entry of the first column is an invariant of an actual cusp. -/
theorem signed_lower_of_equal_cusps {g h : SL(2,ℤ)} (same : fourierCuspPlace N g = fourierCuspPlace N h) :
    (h 1 0 : ZMod N) = g 1 0 ∨ (h 1 0 : ZMod N) = -(g 1 0 : ZMod N) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (fourierCuspPlace_eq_iff N g h).mp same
  obtain ⟨_,d,c⟩ := (Gamma1_mem N a).mp ha
  have plus (k : ℤ) : ((a*g*T^k) 1 0 : ZMod N) = g 1 0 := by
    have col : (a*g*T^k) 1 0 = (a*g) 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul,coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]
    rw [col]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul,c,d,
      zero_mul,one_mul,zero_add]
  rcases (mem_sup_negative _ _).mp hb with pos|neg
  · obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp pos
    exact Or.inl (plus k)
  · obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp neg
    have nb : b = -(T^k) := neg_eq_iff_eq_neg.mp hk.symm
    refine Or.inr ?_
    rw [nb,mul_neg]
    change ((-((a*g*T^k) 1 0):ℤ):ZMod N) = _
    rw [Int.cast_neg,plus]

/-- In the model with rational infinity, at levels prime to six the individual
rational cusps are precisely the classes with lower entry zero modulo N. -/
theorem fourierCusp_fixed_iff_lower_zero (cop : N.Coprime 6) (g : SL(2,ℤ)) :
    (∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • fourierCuspPlace N g = fourierCuspPlace N g) ↔
      (g 1 0 : ZMod N) = 0 := by
  constructor
  · intro fixed
    let u := ZMod.unitOfCoprime 2 (cop.of_dvd_right (by decide : 2 ∣ 6)).symm
    obtain ⟨σ,hs⟩ := exists_fourier_determinant N u
    obtain ⟨h,rel⟩ := exists_determinant_lift (NeZero.ne N) u g
    have eqn := (fixed σ).symm.trans (fourierCuspPlace_galois N σ (hs ▸ rel))
    have low : (g 1 0 : ZMod N) = 2*(h 1 0 : ZMod N) := rel.2.2.1
    rcases signed_lower_of_equal_cusps eqn with plus|minus
    · rw [plus] at low
      linear_combination -low
    · rw [minus] at low
      let three := ZMod.unitOfCoprime 3 (cop.of_dvd_right (by decide : 3 ∣ 6)).symm
      apply three.mul_right_inj.mp
      change 3*(g 1 0 : ZMod N) = 3*0
      linear_combination low
  · intro van σ
    let t : (ZMod N)ˣ := levelDeterminant ⟨N,NeZero.pos N⟩ (fourierConjugate σ)
    obtain ⟨h,rel⟩ := exists_determinant_lift (NeZero.ne N) t g
    have lower : (h 1 0 : ZMod N) = 0 := t.mul_right_inj.mp (rel.2.2.1.symm.trans (van.trans (mul_zero _).symm))
    rw [fourierCuspPlace_galois N σ rel]
    exact fourierCuspPlace_of_column rel.1.symm (lower.trans van.symm)

end OggCES.J1.Cuspidal

