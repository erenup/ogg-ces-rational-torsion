import OggCES.ParabolicNormDescent
import OggCES.TernaryPatternBaseCases
import OggCES.TernaryTowerCubePattern

/-! # Supported cubic descent below depth two at three -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor LargePrime PadicDisc CubicCharacter CongruenceFourier

private theorem no_three {N : ℕ} (good : GoodFactors N) : ¬3 ∣ N :=
  (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp (good_coprime_three good)

theorem coprime_norm_degree {M r : ℕ} (rt : (r:ZMod 3)=1) : (ParabolicNorm.indexAt M r).Coprime 3 := by
  apply Nat.Coprime.symm
  apply (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
  intro h
  have z := (ZMod.natCast_eq_zero_iff _ 3).mpr h
  by_cases d : r ∣ M
  · simp [ParabolicNorm.indexAt,d,rt] at z
  · simp [ParabolicNorm.indexAt,d,rt] at z
    exact (by decide : (1:ZMod 3)+1 ≠ 0) z

/-- When all primes dividing N are 1 modulo 3, a rational function with
divisible open divisor and a cube root in the tower is a rational scalar
times a cube in the same rational field. -/
theorem scalar_cube_good {N : ℕ} (pos : 0 < N) (good : GoodFactors N) (f : Functions N)
    (allowed : Allowed (openDivisor pos.ne') 3 f) (root : ∃ x : tower, x^3 = fieldEmbedding N f.toMul.val) :
    ∃ (c : ℚˣ) (h : Functions N), f = Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c) + 3 • h := by
  have nt := no_three good
  obtain ⟨i,k,c,h,di,nc,nh,fac⟩ := kernel_away_from_nine pos (fun q ↦ nt ((by decide : 3 ∣ 9).trans q))
    f.toMul.val f.toMul.ne_zero root
  let u := Units.mk0 c nc
  let C : Functions N := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom u)
  let H : Functions N := Additive.ofMul (Units.mk0 h nh)
  have feq : f = C + k.val • jUnit N + 3 • H := by
    apply Additive.toMul.injective
    apply Units.ext
    change f.toMul.val = (c:jField N)*rationalJ N^k.val*h^3
    simpa only [di nt,ZMod.val_zero,pow_zero,mul_one] using fac
  have zc : openDivisor pos.ne' C = 0 := rational_constant_open_divisor pos u
  obtain ⟨D,hd⟩ := allowed
  have degree := congrArg (degreeAtZero pos) hd
  simp [feq,zc,degreeAtZero_j] at degree
  change (k.val:ℤ)*(CongruenceSubgroup.Gamma0 N).index + 3*degreeAtZero pos (openDivisor pos.ne' H)
    = 3*degreeAtZero pos D at degree
  have dvd : (3:ℤ) ∣ (k.val:ℤ)*(CongruenceSubgroup.Gamma0 N).index :=
    ⟨degreeAtZero pos D-degreeAtZero pos (openDivisor pos.ne' H),by linarith⟩
  have prod : 3 ∣ k.val*(CongruenceSubgroup.Gamma0 N).index := by exact_mod_cast dvd
  have dk := ((by decide : Nat.Prime 3).dvd_mul.mp prod).resolve_right (good_index pos good)
  have zk : k.val=0 := by have := ZMod.val_lt k; omega
  exact ⟨u,H,by simpa only [zk,zero_nsmul,add_zero] using feq⟩

/-- The descended lower function retains the Fourier exponents at multiples
of r. The remaining upper-level factor is a rational modular unit times a cube. -/
theorem descend_below_nine {N r : ℕ} (pos : 0 < N) (hr : r.Prime) (dr : r ∣ N)
    (cop : (ParabolicNorm.indexAt (N/r) r).Coprime 3) (depth : ¬9 ∣ N) (index : ¬3 ∣ (CongruenceSubgroup.Gamma0 N).index)
    (f : Functions N) (allowed : Allowed (openDivisor pos.ne') 3 f)
    (support : ∀ n > 0, ¬r ∣ n → rationalFourierPattern 3 N f n = 0) :
    ∃ v : Functions (N/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd pos dr) hr.pos).ne') 3 v ∧
      (∀ n > 0, rationalFourierPattern 3 (N/r) v n = rationalFourierPattern 3 N f (n*r)) ∧
      Splits (openDivisor pos.ne') 3 (f-pull N r v) := by
  let hm := Nat.div_pos (Nat.le_of_dvd pos dr) hr.pos
  have eqN := Nat.mul_div_cancel' dr
  have lev : r*(N/r) ∣ N := by rw [eqN]
  have raw {L M : ℕ} (eqn : L = r*M) (lp : 0<L) (mp : 0<M)
      (co : (ParabolicNorm.indexAt M r).Coprime 3) (f : Functions L)
      (allow : Allowed (openDivisor lp.ne') 3 f)
      (supp : ∀ n > 0, ¬r ∣ n → rationalFourierPattern 3 L f n = 0) :
      ∃ v : Functions M, Allowed (openDivisor mp.ne') 3 v ∧ ∃ y : tower, y^3 = fieldEmbedding L
        (f.toMul.val / degeneracy hr.ne_zero (eqn ▸ dvd_rfl) v.toMul.val) := by
    subst L
    exact ParabolicNorm.descend_supported mp hr co f allow supp
  obtain ⟨v,hv,root⟩ := raw eqN.symm pos hm cop f allowed support
  have pv : (pull N r v).toMul.val = degeneracy hr.ne_zero lev v.toMul.val := by
    unfold pull
    rw [dif_pos ⟨hr.ne_zero,dr⟩]
    rfl
  let g := f - pull N r v
  have gr : ∃ y : tower, y^3 = fieldEmbedding N g.toMul.val := by
    simpa only [g,toMul_sub,Units.val_div_eq_div_val,pv] using root
  have ga : Allowed (openDivisor pos.ne') 3 g := by
    obtain ⟨D,df⟩ := allowed
    obtain ⟨E,dv⟩ := hv
    refine ⟨D-Degeneracy.pullDivisor hm.ne' pos.ne' hr.ne_zero lev E,?_⟩
    change openDivisor pos.ne' (f-pull N r v) = _
    rw [map_sub,Degeneracy.pull_principal_quotient pos.ne' hr.ne_zero dr,df,dv,map_nsmul,nsmul_sub]
  have zero := tower_cube_pattern pos depth g gr
  have mem : rationalFourierPattern 3 N g ∈ realized pos := zero ▸ (realized pos).zero_mem
  refine ⟨v,hv,?_,splits_of_realized_prime_to_index pos depth index g ga mem⟩
  intro n _
  have e := congrFun zero (n*r)
  change rationalFourierPattern 3 N (f-pull N r v) (n*r) = 0 at e
  rw [map_sub,Pi.sub_apply,rationalFourierPattern_pull hr dr] at e
  have eqn : rationalFourierPattern 3 N f (n*r) - rationalFourierPattern 3 (N/r) v n = 0 := by
    simpa only [patternB,if_pos (dvd_mul_left r n),Nat.mul_div_cancel n hr.pos] using e
  exact (sub_eq_zero.mp eqn).symm

/-- The descended lower function retains the Fourier exponents at multiples
of r. Here all primes dividing the level are 1 modulo 3. -/
theorem descend_good {N r : ℕ} (pos : 0 < N) (hr : r.Prime) (dr : r ∣ N) (good : GoodFactors N)
    (f : Functions N) (allowed : Allowed (openDivisor pos.ne') 3 f)
    (support : ∀ n > 0, ¬r ∣ n → rationalFourierPattern 3 N f n = 0) :
    ∃ v : Functions (N/r), Allowed (openDivisor (Nat.div_pos (Nat.le_of_dvd pos dr) hr.pos).ne') 3 v ∧
      (∀ n > 0, rationalFourierPattern 3 (N/r) v n = rationalFourierPattern 3 N f (n*r)) ∧
      Splits (openDivisor pos.ne') 3 (f-pull N r v) :=
  descend_below_nine pos hr dr (coprime_norm_degree (good r hr dr))
    (fun h ↦ no_three good ((by decide : 3 ∣ 9).trans h)) (good_index pos good) f allowed support

end OggCES.J0.TernaryUnits
