import OggCES.CubicRemoveSquareDepletion
import OggCES.DyadicHeckeRelation
import OggCES.GammaZeroHeckeRelation

/-! # Removing the depleted condition at an odd square divisor -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier PadicDisc ParabolicNorm FourierDivisor LargePrime CubicDescent

/-- For an odd prime r with r∣M, the rational norm separates the
Uᵣ-depleted part at level rM from a pullback from level M. -/
theorem dyadic_square_depletion {r M : ℕ} [Fact r.Prime] (mp : 0 < M)
    (bad : r∣M) (odd : Odd r) (lower : OggCES.UnitFactorization (openDivisor mp.ne') 2)
    (depleted : ∀ g : Functions (r*M),
      Allowed (openDivisor (Nat.mul_pos (Fact.out (p:=r.Prime)).pos mp).ne') 2 g →
      patternU r (rationalFourierPattern 2 (r*M) g)=0 →
      Splits (openDivisor (Nat.mul_pos (Fact.out (p:=r.Prime)).pos mp).ne') 2 g) :
    OggCES.UnitFactorization (openDivisor (Nat.mul_pos (Fact.out (p:=r.Prime)).pos mp).ne') 2 := by
  intro f D hd
  let prime : r.Prime := Fact.out
  let np := Nat.mul_pos prime.pos mp
  let F := fieldNorm mp prime f
  let δ := (Units.map (degeneracy prime.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
  let H := normTwist mp prime f
  obtain ⟨W,hw⟩ := normTwist_allowed (r:=r) mp f (show Allowed (openDivisor np.ne') 2 f from ⟨D,hd⟩)
  have dg : Allowed (openDivisor np.ne') 2 (f-H) := by
    refine ⟨D-W,?_⟩
    rw [map_sub,hd,show openDivisor np.ne' H = 2 • W from hw,nsmul_sub]
  have r1 : (r:ZMod 2) = 1 := by
    obtain ⟨k,hk⟩ := odd
    rw [hk]
    push_cast
    rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  let e := rationalFourierPattern 2 (r*M) f
  have pg : rationalFourierPattern 2 (r*M) (f-H) = depletion r e := by
    rw [map_sub,show rationalFourierPattern 2 (r*M) H = _ from normTwist_pattern 2 mp bad f]
    funext n
    change e n - patternB r (patternU r e) n = e n - (r:ZMod 2)⁻¹*patternB r (patternU r e) n
    simp [r1]
  have dep : patternU r (rationalFourierPattern 2 (r*M) (f-H)) = 0 := by
    rw [pg]
    exact patternU_depletion _ prime.pos (r1 ▸ one_ne_zero)
  have df : openDivisor mp.ne' F = 2 • BadHecke.pushDivisor (r:=r) mp D := by
    rw [show openDivisor mp.ne' F = _ from fieldNorm_divisor mp prime f,hd,map_nsmul]
  obtain ⟨u,h,du,eqn⟩ := lower F _ df
  have dU : openDivisor np.ne' (δ u)=0 := by
    change openDivisor np.ne' ((Units.map (degeneracy prime.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive u)=0
    rw [Degeneracy.pull_principal mp.ne' np.ne',du,map_zero]
  have divH : Splits (openDivisor np.ne') 2 H := by
    refine ⟨δ u,δ h,dU,?_⟩
    change δ F=_
    rw [eqn,map_add,map_nsmul]
  change Splits (openDivisor np.ne') 2 f
  simpa only [sub_add_cancel] using splits_add (depleted (f-H) dg dep) divH

/-- Away from the level, good-prime Hecke recurrences identify the
coefficient at every index coprime to N with the coefficient at one. -/
theorem dyadic_pattern_coprime {N n : ℕ} (np : 0<N) (f : Functions N)
    (allowed : Allowed (openDivisor np.ne') 2 f) (hn : 0<n) (cop : n.Coprime N) :
    rationalFourierPattern 2 N f n = rationalFourierPattern 2 N f 1 := by
  let _ : NeZero N := ⟨np.ne'⟩
  let e := rationalFourierPattern 2 N f
  apply (gcd_of_depleted_factors e (L:=N) hn (UpstreamModular.gammaZero_hecke_relation _ 2 f allowed) ?_).trans
    (congrArg e cop.gcd_eq_one)
  exact fun q hq qn qL ↦ (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qn qL cop).elim

/-- At an odd prime power an r-depleted pattern is constant off r²
and zero on multiples of r². -/
theorem dyadic_prime_power_depleted_pattern {r : ℕ} (prime : r.Prime) (odd : Odd r) (a : ℕ)
    (f : Functions (r^a)) (div : Allowed (openDivisor (pow_ne_zero _ prime.ne_zero)) 2 f)
    (dep : patternU r (rationalFourierPattern 2 _ f)=0) (n : ℕ) :
    rationalFourierPattern 2 _ f n = if r^2∣n then 0 else rationalFourierPattern 2 _ f 1 := by
  let e := rationalFourierPattern 2 _ f
  have away : r ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) odd
  have coeff {k : ℕ} (kp : 0<k) (hk : ¬r∣k) : e k=e 1 :=
    dyadic_pattern_coprime (pow_pos prime.pos _) f div kp ((prime.coprime_iff_not_dvd.mpr hk).symm.pow_right a)
  by_cases sq : r^2∣n
  · rw [if_pos sq]
    cases n with
    | zero => rfl
    | succ n => exact square_zero prime away (fun n _ ↦ congrFun dep n) (Nat.succ_pos n) sq
  rw [if_neg sq]
  have pos : 0<n := Nat.pos_of_ne_zero (fun eq ↦ sq (eq ▸ dvd_zero _))
  by_cases dv : r∣n
  · obtain ⟨b,rfl⟩ := dv
    have nb : ¬r∣b := fun hb ↦ sq (by simpa [pow_two] using Nat.mul_dvd_mul_left r hb)
    have val := congrFun dep b
    change (r:ZMod 2)*e (b*r) + (if r∣b then 0 else e b) = 0 at val
    have r1 : (r:ZMod 2) = 1 := by obtain ⟨k,hk⟩ := odd; rw [hk]; push_cast; rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
    rw [if_neg nb,coeff (Nat.pos_of_mul_pos_left pos) nb,r1,one_mul] at val
    change e (r*b) = e 1
    rw [Nat.mul_comm]
    have h : e (b*r) = -e 1 := eq_neg_of_add_eq_zero_left val
    simpa using h
  · exact coeff pos dv

end OggCES.J0.DyadicCharacter

