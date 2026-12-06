import OggCES.CubicTwistEllipticOrders
import OggCES.CubicDepletedInduction
import OggCES.CubicRealizedAllLevels

/-! # Passing the ordinary open-divisor factorization through the cubic induction -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier FourierDivisor PadicDisc LargePrime TernaryUnits

/-- A depleted function with triple interior orders has the same cubic Euler
pattern as a function with a triple divisor on the coarse curve. -/
theorem exists_open_same_pattern {N r : ℕ} [Fact r.Prime] (np : 0 < N) (away : r ≠ 3) (sq : r^2 ∣ N)
    (f : Functions N) (inside : InteriorMultiple 3 f) (dep : patternU r (rationalFourierPattern 3 N f) = 0) :
    ∃ h : Functions N, Allowed (openDivisor np.ne') 3 h ∧ rationalFourierPattern 3 N h = rationalFourierPattern 3 N f := by
  let rp := (Fact.out : r.Prime).pos
  obtain ⟨M,rfl⟩ := (dvd_pow_self r (by decide : 2 ≠ 0)).trans sq
  have bad : r ∣ M := Nat.dvd_of_mul_dvd_mul_left rp (by simpa only [pow_two] using sq)
  have mp := Nat.pos_of_mul_pos_left np
  let w := normTwist mp (Fact.out : r.Prime) f
  have zero : rationalFourierPattern 3 (r*M) w = 0 := by
    rw [show w = normTwist mp Fact.out f from rfl,normTwist_pattern 3 mp bad,dep]
    funext n
    simp [patternB]
  exact ⟨f-w,quotient_twist_open mp bad away f inside,by rw [map_sub,zero,sub_zero]⟩

private theorem dilate_interior {M s n : ℕ} (sp : 0 < s) (y : Functions M) (inside : InteriorMultiple n y) :
    InteriorMultiple n ((Units.map (degeneracy sp.ne' (dvd_refl (s*M))).toMonoidHom).toAdditive y) := by
  intro z
  change (n:ℤ) ∣ -WithZero.log (towerValuation z (rationalFixedEmbedding (s*M) (degeneracy sp.ne' (dvd_refl _) y.toMul.val)).val)
  rw [← multiply_degeneracy sp,← divide_dilatePoint sp z,← towerValuation_divide sp,towerDivide_multiply]
  apply inside

/-- If the open-divisor factorization holds at level M, then a function at
3M depleted at r splits, including when M has elliptic points of order three. -/
theorem splits_depleted_of_open_factorization {M r : ℕ} [Fact r.Prime] (mp : 0 < M) (three : 3 ∣ M)
    (away : r ≠ 3) (sq : r^2 ∣ M) (low : OggCES.UnitFactorization (openDivisor mp.ne') 3)
    (f : Functions (3*M)) (inside : InteriorMultiple 3 f) (dep : patternU r (rationalFourierPattern 3 (3*M) f)=0) :
    Splits (openDivisor (Nat.mul_pos (by decide : 0 < 3) mp).ne') 3 f := by
  let prime : Nat.Prime 3 := by decide
  let np := Nat.mul_pos prime.pos mp
  let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let F := ParabolicNorm.fieldNorm mp prime f
  let P := Forgetful.pullFunctions (dvd_mul_left M 3)
  let δ := (Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive
  obtain ⟨i,y,h,aF,iy,fac,keep⟩ := depleted_induction_factors mp three away (sq.trans (dvd_mul_left M 3)) f inside dep
  obtain ⟨B,dB⟩ := aF
  obtain ⟨a,b,da,eb⟩ := low F B dB
  obtain ⟨z,⟨C,dC⟩,ps⟩ := exists_open_same_pattern mp away sq y iy (keep r Fact.out away dep).2
  obtain ⟨u,l,du,eu⟩ := low z C dC
  have eu' : rationalFourierPattern 3 M u = rationalFourierPattern 3 M y := by
    rw [eu,map_add,map_nsmul] at ps
    funext n
    simpa [nsmul_eq_mul,show (3:ZMod 3)=0 by decide] using congrFun ps n
  have ad : Allowed (openDivisor np.ne') 3 (δ y) :=
    (open_iff_interior_nine np nine _).mpr (dilate_interior prime.pos y iy)
  have dunit : openDivisor np.ne' (δ u) = 0 := by
    change openDivisor np.ne' ((Units.map (degeneracy prime.ne_zero (dvd_refl (3*M))).toMonoidHom).toAdditive u) = 0
    rw [Degeneracy.pull_principal mp.ne' np.ne',du,map_zero]
  have splitδ := (splits_iff_realized np (δ y) ad).mpr (show rationalFourierPattern 3 (3*M) (δ y) ∈ realized np from by
    refine ⟨δ u,dunit,?_⟩
    funext n
    rw [pattern_of_dilation 3 prime.ne_zero (dvd_refl (3*M)) u (δ u) rfl,
      pattern_of_dilation 3 prime.ne_zero (dvd_refl (3*M)) y (δ y) rfl,eu'])
  have pulled : Splits (openDivisor np.ne') 3 (P F) := by
    refine ⟨P a,P b,?_,?_⟩
    · change openDivisor np.ne' (Forgetful.pullFunctions (dvd_mul_left M 3) a) = 0
      rw [Forgetful.pull_principal mp.ne' np.ne',da,map_zero]
    · change P F = P a+3 • P b
      rw [eb,map_add,map_nsmul]
  have eta : openDivisor np.ne' (i.val • rationalEtaNine np nine) = 0 := by
    rw [map_nsmul,(rationalEtaNine_spec np nine).2.1,nsmul_zero]
  change f = P F + (i.val • rationalEtaNine np nine + δ y + 3 • h) at fac
  rw [fac]
  exact splits_add pulled (splits_add (splits_add (splits_unit eta) splitδ) ⟨0,h,map_zero _,(zero_add _).symm⟩)

end OggCES.J0.CubicDescent

