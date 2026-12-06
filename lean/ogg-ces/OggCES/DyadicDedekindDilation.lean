import Theorems.Thm_dedekindSum_jacobiSym_mod_eight
import Theorems.Thm_rademacher_phi_level_congruence
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-! # The Rademacher phase of an odd square dilation -/

namespace OggCES.J0.DyadicCharacter

/-- Difference of the two Rademacher phases for a matrix with lower-left
entry tc and its companion under z ↦ tz, with c positive. -/
def dilationPhase (t c : ℕ) (a d : ℤ) : ℚ :=
  ((a+d:ℤ):ℚ) / ((t*c:ℕ):ℚ) - 12*dedekindSum d (t*c) -
    (((a+d:ℤ):ℚ) / (c:ℚ) - 12*dedekindSum d c)

private theorem jacobi_congruence_int {k : ℕ} (positive : 0<k) (odd : Odd k) {d : ℤ}
    (cop : IsCoprime d (k:ℤ)) :
    ∃ z : ℤ, 12*(k:ℚ)*dedekindSum d k = (k:ℚ)+1-2*(jacobiSym d k:ℚ)+8*z := by
  let h := (d % (k:ℤ)).toNat
  have eqh : (h:ℤ) = d % (k:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast positive.ne'))
  have gcd : h.Coprime k := by
    change h.gcd k = 1
    have m := Int.gcd_emod d (k:ℤ)
    rw [← eqh,Int.gcd_natCast_natCast,Int.isCoprime_iff_gcd_eq_one.mp cop] at m
    exact m
  have reduced : dedekindSum (h:ℤ) k = dedekindSum d k := by
    have e : (h:ℤ)+(d/k)*k=d := by rw [eqh]; exact Int.emod_add_ediv_mul d k
    rw [← dedekindSum_add_mul (h:ℤ) (d/k) k,e]
  have sym : jacobiSym (h:ℤ) k = jacobiSym d k := eqh ▸ (jacobiSym.mod_left d k).symm
  simpa only [reduced,sym] using dedekindSum_jacobiSym_mod_eight h k odd gcd

/-- Every dilation phase is integral and is a multiple of gcd(t−1,12). -/
theorem dilation_phase_integral {t c : ℕ} (tp : 0<t) (cp : 0<c) (a b d : ℤ)
    (det : a*d-b*((t*c:ℕ):ℤ)=1) :
    ∃ z : ℤ, dilationPhase t c a d = (Nat.gcd (t-1) 12:ℕ)*(z:ℚ) := by
  have mod : a*d ≡ 1 [ZMOD ((t*c:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-b,by linarith only [det]⟩
  obtain ⟨z,hz⟩ := rademacher_phi_level_congruence t c tp a d mod
  refine ⟨z,?_⟩
  unfold dilationPhase
  rw [← hz]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr tp.ne',Nat.cast_ne_zero.mpr cp.ne']
  ring

/-- For odd lower entries the eighth-root phase is determined explicitly by
two Jacobi symbols. This retains its sign, including for negative d. -/
theorem dilation_phase_mod_eight {t c : ℕ} (tp : 0<t) (cp : 0<c) (ot : Odd t) (oc : Odd c)
    (a b d z : ℤ) (det : a*d-b*((t*c:ℕ):ℤ)=1) (value : dilationPhase t c a d = z) :
    (t:ZMod 8)*c*z = (1-t)*(a+d-1) + 2*((jacobiSym d (t*c):ZMod 8)-t*(jacobiSym d c:ZMod 8)) := by
  have cop : IsCoprime d ((t*c:ℕ):ℤ) := ⟨a,-b,by linarith only [det]⟩
  have small : IsCoprime d (c:ℤ) := cop.of_isCoprime_of_dvd_right (by exact_mod_cast (dvd_mul_left c t))
  obtain ⟨u,hu⟩ := jacobi_congruence_int (Nat.mul_pos tp cp) (ot.mul oc) cop
  obtain ⟨v,hv⟩ := jacobi_congruence_int cp oc small
  have eqn : ((t:ℤ)*c)*z = (1-(t:ℤ))*(a+d-1) +
      2*(jacobiSym d (t*c) - (t:ℤ)*jacobiSym d c) + 8*((t:ℤ)*v-u) := by
    apply Int.cast_injective (α:=ℚ)
    unfold dilationPhase at value
    push_cast at hu hv value ⊢
    have ht : (t:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr tp.ne'
    have hc : (c:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr cp.ne'
    field_simp [ht,hc] at value
    linear_combination -value - hu + (t:ℚ)*hv
  simpa [show (8:ZMod 8)=0 by decide] using congrArg (Int.castRingHom (ZMod 8)) eqn

/-- Every odd integer squares to one modulo eight. -/
theorem odd_square_mod_eight {r : ℕ} (odd : Odd r) : (r:ZMod 8)^2=1 := by
  obtain ⟨k,hk⟩ := odd
  rw [hk]
  push_cast
  exact (by decide : ∀ x : ZMod 8, (2*x+1)^2=1) k

/-- The actual Rademacher phase difference is divisible by eight for every
odd square dilation when the lower entries of the matrices are odd. -/
theorem odd_square_dilation_phase {r c : ℕ} (rp : 0<r) (cp : 0<c) (odd : Odd r) (oc : Odd c)
    (a b d : ℤ) (det : a*d-b*((r^2*c:ℕ):ℤ)=1) : ∃ k : ℤ, dilationPhase (r^2) c a d = 8*k := by
  obtain ⟨w,hw⟩ := dilation_phase_integral (pow_pos rp _) cp a b d det
  let z : ℤ := (Nat.gcd (r^2-1) 12:ℕ)*w
  have hz : dilationPhase (r^2) c a d = (z:ℚ) := by simpa only [z,Int.cast_mul,Int.cast_natCast] using hw
  have cop : IsCoprime d ((r^2*c:ℕ):ℤ) := ⟨a,-b,by linarith only [det]⟩
  have co : IsCoprime d (r:ℤ) := cop.of_isCoprime_of_dvd_right (by exact_mod_cast (dvd_pow_self r (by decide : 2≠0)).trans (dvd_mul_right (r^2) c))
  have jac : jacobiSym d (r^2*c) = jacobiSym d c := by
    rw [jacobiSym.mul_right' _ (pow_ne_zero 2 rp.ne') cp.ne',jacobiSym.pow_right]
    rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp co) with h|h <;> rw [h] <;> ring
  have e := dilation_phase_mod_eight (pow_pos rp 2) cp odd.pow oc a b d z det hz
  rw [jac,Nat.cast_pow,odd_square_mod_eight odd] at e
  have zero : (c:ZMod 8)*(z:ZMod 8)=0 := by simpa using e
  obtain ⟨j,hj⟩ := oc
  have unit : IsUnit (c:ZMod 8) := by
    rw [hj]
    push_cast
    exact (by decide : ∀ x : ZMod 8, IsUnit (2*x+1)) j
  have zd := (ZMod.intCast_zmod_eq_zero_iff_dvd z 8).mp ((unit.mul_right_inj.mp (by simpa using zero) : (z:ZMod 8)=0))
  obtain ⟨k,hk⟩ := zd
  exact ⟨k,by rw [hz,hk]; push_cast; rfl⟩

end OggCES.J0.DyadicCharacter

