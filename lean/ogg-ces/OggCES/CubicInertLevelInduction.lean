import OggCES.CubicDeepNoTameInduction
import OggCES.CubicShallowEtaUnit

/-! # The induction for levels with no tame cubic Dirichlet character down to 3K -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime

set_option maxHeartbeats 1000000 in
/-- If 3 ∤ φ(K) and K has a divisor congruent to two modulo three,
all levels 3ᵛK, v ≥ 2, reduce to the single interior factorization on level 3K. -/
theorem cubic_factorization_from_three {K s : ℕ} (kp : 0 < K) (cop : Nat.Coprime 3 K)
    (tame : K.totient.Coprime 3) (sp : 0 < s) (div : s ∣ K) (res : (s:ZMod 3)=2)
    (lower : ∀ y : Functions (3*K), InteriorMultiple 3 y → Splits (openDivisor (by positivity : 0 < 3*K).ne') 3 y)
    (k : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 3^(k+2)*K) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  apply cubic_factorization_from_nine kp cop tame _ k np shape
  have mp : 0 < 3*K := by positivity
  have first := factorization_of_three_correction (M := 3*K) (v := 2) (K := K) mp (dvd_mul_right 3 K)
    (by ring) kp cop tame (by
      obtain ⟨w,dw,_,ow,cw⟩ := shallow_eta_correction mp sp (Nat.mul_dvd_mul_left 3 div)
      exact ⟨w,dw,by rw [ow]; push_cast; rw [res]; decide,cw⟩) lower
  have transport {L : ℕ} (lp : 0 < L) (eqn : L = 9*K)
      (h : OggCES.UnitFactorization (openDivisor lp.ne') 3) :
      OggCES.UnitFactorization (openDivisor (N:=9*K) (by positivity)) 3 := by
    subst L
    exact h
  exact transport (Nat.mul_pos (by decide : 0 < 3) mp) (by ring) first

end OggCES.J0.CubicDescent
