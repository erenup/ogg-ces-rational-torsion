import OggCES.CubicNormThreeSplit
import OggCES.QuadraticDirichletRestriction
import OggCES.CubicSupportedNormInert

/-! # Isolating the coefficients prime to three on a level divisible by three -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits ParabolicNorm DyadicCharacter CubicCharacter
local notation "pat" => rationalFourierPattern 3

/-- The forgetful pullback to 3N followed by the other degeneracy norm
returns to level N and erases exactly the Euler coefficients at multiples
of three. The norm acquires a divisible coarse divisor even if the original
function was only known to have triple analytic interior orders. -/
theorem mask_at_three {N : ℕ} (np : 0<N) (three : 3∣N) (f : Functions N)
    (inside : InteriorMultiple 3 f) :
    ∃ F : Functions N, Allowed (openDivisor np.ne') 3 F ∧
      (openDivisor np.ne' f=0 → openDivisor np.ne' F=0) ∧
      ∀ n, pat N F n=if 3∣n then 0 else pat N f n := by
  let pr := Nat.prime_three
  let np' := Nat.mul_pos pr.pos np
  let inc := Forgetful.pullFunctions (dvd_mul_left N 3)
  let y := inc f
  have iy : InteriorMultiple 3 y := by
    intro z
    simpa only [y,inc,fieldEmbedding_pullFunctions] using inside z
  have ev := norm_three_split np three y iy
  refine ⟨fieldNorm np pr y,ev.1,?_,?_⟩
  · intro unit
    have zero : openDivisor np'.ne' y=0 := by
      change openDivisor np'.ne' (Forgetful.pullFunctions (dvd_mul_left N 3) f)=0
      rw [Forgetful.pull_principal np.ne' np'.ne',unit,map_zero]
    rw [fieldNorm_divisor np pr y,zero,map_zero]
  · intro n
    simpa only [y,inc,pattern_forget] using ev.2.2.1 n

/-- At 3M with 3 ∤ M, a function with its coefficients at 3-multiples
erased suffices to prove cubic factorization once level M is known. -/
theorem split_from_ternary_mask {M : ℕ} (mp : 0<M) (free : ¬3∣M)
    (low : OggCES.UnitFactorization (openDivisor mp.ne') 3) (f : Functions (3*M))
    (allow : Allowed (openDivisor (Nat.mul_pos Nat.prime_three.pos mp).ne') 3 f)
    (masked : ∀ F : Functions (3*M), Allowed (openDivisor (Nat.mul_pos Nat.prime_three.pos mp).ne') 3 F →
      (∀ n, 3∣n → pat (3*M) F n=0) → Splits (openDivisor (Nat.mul_pos Nat.prime_three.pos mp).ne') 3 F) :
    Splits (openDivisor (Nat.mul_pos Nat.prime_three.pos mp).ne') 3 f := by
  let np := Nat.mul_pos Nat.prime_three.pos mp
  obtain ⟨F,hF,_,ev⟩ := mask_at_three np (dvd_mul_right 3 M) f (interior_of_open np f allow)
  have fac := masked F hF (fun n d => (ev n).trans (if_pos d))
  have rem : Allowed (openDivisor np.ne') 3 (f-F) := by
    obtain ⟨A,df⟩ := allow
    obtain ⟨B,dF⟩ := hF
    exact ⟨A-B,by rw [map_sub,df,dF,nsmul_sub]⟩
  have cop : (indexAt M 3).Coprime 3 := by rw [indexAt,if_neg free]; decide
  have split := splits_supported_of_coprime_index Nat.prime_three mp cop low (f-F) rem (by
    intro n _ no
    rw [map_sub,Pi.sub_apply,ev,if_neg no,sub_self])
  simpa only [sub_add_cancel] using splits_add split fac

end OggCES.J0.CubicDescent

