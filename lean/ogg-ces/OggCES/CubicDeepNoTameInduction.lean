import OggCES.CubicCorrectionDescent
import OggCES.CubicTameFreeTranslation
import OggCES.CubicNormThreeSplit

/-! # Induction at three for levels without tame cubic Dirichlet characters -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier CongruenceFourier CubicCharacter FourierDivisor PadicDisc ParabolicNorm LargePrime

set_option maxHeartbeats 1500000 in
/-- At 3M the norm and cyclic descent reduce the problem to two functions on M.
This step includes the shallow case 9 ∥ 3M whenever an order-correcting unit is given. -/
theorem factorization_of_three_correction {M v K : ℕ} (mp : 0 < M) (three : 3 ∣ M)
    (shape : 3*M = 3^v*K) (kp : 0 < K) (cop : Nat.Coprime 3 K) (tame : K.totient.Coprime 3)
    (correction : ∃ w : Functions (3*M),
      openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne' w = 0 ∧ (cuspOrder w : ZMod 3) ≠ 0 ∧
      IsTranslationCharacter M (dividedUnit (by decide : 0 < 3) w).val 1)
    (lower : ∀ y : Functions M, InteriorMultiple 3 y → Splits (openDivisor mp.ne') 3 y) :
    OggCES.UnitFactorization (openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne') 3 := by
  intro f D hd
  let prime : Nat.Prime 3 := by decide
  let np := Nat.mul_pos prime.pos mp
  let F := fieldNorm mp prime f
  let P := Forgetful.pullFunctions (dvd_mul_left M 3)
  let g := f-P F
  let δ := (Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive
  have inside := interior_of_open np f (show Allowed (openDivisor np.ne') 3 f from ⟨D,hd⟩)
  obtain ⟨low,high,_,pg,_⟩ := norm_three_split mp three f inside
  have ig : InteriorMultiple 3 g := interior_of_open np g high
  have span := supported_character_span mp three shape kp cop tame g ig (fun n _ no ↦ (pg n).trans (if_neg no))
  obtain ⟨w,dw,ow,cw⟩ := correction
  obtain ⟨u,y,h,du,iy,eg⟩ := corrected_cyclic_descent mp three g w ig dw ow cw span
  obtain ⟨a,b,da,eb⟩ := lower F (interior_of_open mp F low)
  obtain ⟨c,d,dc,ed⟩ := lower y iy
  have pa : openDivisor np.ne' (P a) = 0 := by
    change openDivisor np.ne' (Forgetful.pullFunctions (dvd_mul_left M 3) a) = 0
    rw [Forgetful.pull_principal mp.ne' np.ne',da,map_zero]
  have dd : openDivisor np.ne' (δ c) = 0 := by
    change openDivisor np.ne' ((Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive c) = 0
    rw [Degeneracy.pull_principal mp.ne' np.ne',dc,map_zero]
  refine ⟨P a+u+δ c, P b+δ d+h, ?_, ?_⟩
  · rw [map_add,map_add,pa,du,dd,add_zero,add_zero]
  · change g = u+δ y+3 • h at eg
    calc f = P F + g := by dsimp only [g]; abel
         _ = _ := by rw [eg,eb,ed,map_add,map_nsmul,map_add,map_nsmul,nsmul_add,nsmul_add]; abel

/-- At every depth at least three the eta correction exists on the rational curve.
An unrestricted cubic factorization at level M therefore gives one at level 3M. -/
theorem factorization_no_tame_deep {M v K : ℕ} (mp : 0 < M) (nine : 9 ∣ M)
    (shape : 3*M = 3^v*K) (kp : 0 < K) (cop : Nat.Coprime 3 K) (tame : K.totient.Coprime 3)
    (lower : OggCES.UnitFactorization (openDivisor mp.ne') 3) :
    OggCES.UnitFactorization (openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne') 3 := by
  apply factorization_of_three_correction mp ((by decide : 3 ∣ 9).trans nine) shape kp cop tame
  · obtain ⟨w,dw,_,ow,cw⟩ := deep_eta_correction mp nine
    exact ⟨w,dw,by rw [ow]; decide,cw⟩
  · intro y iy
    obtain ⟨E,he⟩ := (open_iff_interior_nine mp nine y).mpr iy
    exact lower y E he

/-- For any prime-to-three factor K with 3 ∤ φ(K), the single level 9K
suffices to establish all levels 3ᵛK with v ≥ 2. -/
theorem cubic_factorization_from_nine {K : ℕ} (kp : 0 < K) (cop : Nat.Coprime 3 K)
    (tame : K.totient.Coprime 3)
    (base : OggCES.UnitFactorization (openDivisor (N := 9*K) (by positivity)) 3)
    (k : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 3^(k+2)*K) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  induction k generalizing N with
  | zero =>
    obtain rfl : N = 9*K := shape
    exact base
  | succ k ih =>
    let M := 3^(k+2)*K
    have mp : 0 < M := Nat.mul_pos (pow_pos (by decide) _) kp
    have lev : 3^((k+1)+2)*K = 3*M := by dsimp only [M]; rw [show (k+1)+2 = (k+2)+1 by omega,pow_succ']; ring
    have high := shape.trans lev
    clear shape
    subst N
    have dv : 9 ∣ M := (show 3^2 ∣ 3^(k+2) from pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ K)
    exact factorization_no_tame_deep mp dv lev.symm kp cop tame (ih mp rfl)

end OggCES.J0.CubicDescent

