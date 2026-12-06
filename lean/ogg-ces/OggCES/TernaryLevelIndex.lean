import OggCES.TernaryDivisorPatterns
import OggCES.BadHeckeCosets

/-! # The degree of the j-map at levels with cubic elliptic points -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open CongruenceSubgroup
open scoped MatrixGroups

private theorem index_step {M r : ℕ} (hm : 0 < M) (hr : r.Prime) :
    (Gamma0 (r*M)).index = (if r ∣ M then r else r+1) * (Gamma0 M).index := by
  let _ : Fact r.Prime := ⟨hr⟩
  have incl : Gamma0 (r*M) ≤ Gamma0 M := fun _ h ↦ GoodHecke.lower_iff.mpr
    ((Int.natCast_dvd_natCast.mpr (dvd_mul_left M r)).trans (GoodHecke.lower_iff.mp h))
  have eqn := Subgroup.relIndex_mul_index incl
  by_cases divides : r ∣ M
  · simpa only [if_pos divides,BadHecke.relative_index hm divides] using eqn.symm
  · simpa only [if_neg divides,GoodHecke.relative_index (hr.coprime_iff_not_dvd.mpr divides)] using eqn.symm

/-- All factors of the level are 1 modulo 3, with arbitrary multiplicity. -/
theorem good_index {N : ℕ} (pos : 0 < N) (good : GoodFactors N) :
    ¬3 ∣ (Gamma0 N).index := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases one : N = 1
    · subst N
      have top : Gamma0 1 = ⊤ := eq_top_iff.mpr fun g _ ↦ GoodHecke.lower_iff.mpr (by simp)
      simp [top]
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd one
    let M := N/r
    have eqn : r*M = N := Nat.mul_div_cancel' dr
    have hm : 0 < M := Nat.div_pos (Nat.le_of_dvd pos dr) hr.pos
    have low := ih M (Nat.div_lt_self pos hr.one_lt) hm
      (fun q hq hd ↦ good q hq (hd.trans (eqn ▸ dvd_mul_left M r)))
    have rt := good r hr dr
    have a : ¬3 ∣ r := fun h ↦ (by decide : (0:ZMod 3) ≠ 1) (((ZMod.natCast_eq_zero_iff r 3).mpr h).symm.trans rt)
    have b : ¬3 ∣ r+1 := by
      intro h
      have z := (ZMod.natCast_eq_zero_iff (r+1) 3).mpr h
      rw [Nat.cast_add_one,rt] at z
      exact (by decide : (1:ZMod 3)+1 ≠ 0) z
    rw [← eqn,index_step hm hr]
    exact fun h ↦ (((by decide : Nat.Prime 3).dvd_mul.mp h).elim (by split <;> assumption) low)

/-- An additional single factor of three multiplies the index by four. -/
theorem three_good_index {N : ℕ} (pos : 0 < N) (good : GoodFactors N) :
    ¬3 ∣ (Gamma0 (3*N)).index := by
  have cop := good_coprime_three good
  have hp : Nat.Prime 3 := by decide
  rw [index_step pos hp,if_neg (hp.coprime_iff_not_dvd.mp cop)]
  exact fun h ↦ (hp.dvd_mul.mp h).elim (by decide) (good_index pos good)

end OggCES.J0.TernaryUnits
