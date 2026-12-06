import OggCES.TernaryEtaPatternRealization
import OggCES.TernaryJDivisorNorm
import OggCES.CubicZeroPatternKernel
import OggCES.ZeroPatternRationalDescent

/-! # From a realized Euler pattern to factorization on the rational open curve -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier CubicCharacter FourierDivisor PadicDisc LargePrime

private theorem subtract_unit {N : ℕ} (pos : 0 < N) (f : Functions N)
    (allowed : Allowed (openDivisor pos.ne') 3 f) (mem : rationalFourierPattern 3 N f ∈ realized pos) :
    ∃ u : Functions N, openDivisor pos.ne' u = 0 ∧ Allowed (openDivisor pos.ne') 3 (f-u) ∧
      rationalFourierPattern 3 N (f-u) = 0 := by
  obtain ⟨u,hu,pat⟩ := mem
  obtain ⟨d,hd⟩ := allowed
  change openDivisor pos.ne' u = 0 at hu
  exact ⟨u,hu,⟨d,by rw [map_sub,hu,sub_zero,hd]⟩,by rw [map_sub,pat,sub_self]⟩

private theorem etaFactor_unit {N : ℕ} (pos : 0 < N) :
    ∃ v : Functions N, v.toMul.val = etaFactor N pos ∧ openDivisor pos.ne' v = 0 := by
  by_cases lev : 3 ∣ N
  · simpa only [etaFactor,dif_pos lev] using rationalEtaCube_modular_unit pos lev
  · exact ⟨0,by change 1 = _; simp [etaFactor,lev],map_zero _⟩

theorem factor_with_j_of_realized {N : ℕ} (pos : 0 < N) (depth : ¬9 ∣ N) (f : Functions N)
    (allowed : Allowed (openDivisor pos.ne') 3 f) (mem : rationalFourierPattern 3 N f ∈ realized pos) :
    ∃ (u : Functions N) (k : ZMod 3) (h : Functions N), openDivisor pos.ne' u = 0 ∧
      f = u + k.val • jUnit N + 3 • h := by
  obtain ⟨u,hu,hg,zero⟩ := subtract_unit pos f allowed mem
  let g := f-u
  have nz : g.toMul.val.val ≠ 0 := fun e ↦ g.toMul.ne_zero (Subtype.ext e)
  obtain ⟨i,k,c,h,_,nc,nh,fac⟩ := kernel_away_from_nine_of_pattern pos depth g.toMul.val nz
    ((openDivisor_multiple_iff pos.ne' g 3).mp hg) zero
  obtain ⟨v,hv,zv⟩ := etaFactor_unit pos
  let C : Functions N := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom (Units.mk0 c nc))
  let H : Functions N := Additive.ofMul (Units.mk0 h nh)
  have zc : openDivisor pos.ne' C = 0 := rational_constant_open_divisor pos _
  have feq : f-u = C + i.val • v + k.val • jUnit N + 3 • H := by
    apply Additive.toMul.injective
    apply Units.ext
    change g.toMul.val = (c:jField N)*v.toMul.val^i.val*rationalJ N^k.val*h^3
    rwa [hv]
  refine ⟨u+C+i.val • v,k,H,by simp [hu,zc,zv],?_⟩
  rw [sub_eq_iff_eq_add.mp feq]
  abel

/-- The rational j-factor disappears from the coarse divisor problem whenever
the degree of X₀(N) over the j-line is prime to three. -/
theorem splits_of_realized_prime_to_index {N : ℕ} (pos : 0 < N) (depth : ¬9 ∣ N)
    (index : ¬3 ∣ (CongruenceSubgroup.Gamma0 N).index) (f : Functions N)
    (allowed : Allowed (openDivisor pos.ne') 3 f) (mem : rationalFourierPattern 3 N f ∈ realized pos) :
    Splits (openDivisor pos.ne') 3 f := by
  obtain ⟨u,k,h,hu,eqn⟩ := factor_with_j_of_realized pos depth f allowed mem
  obtain ⟨D,hd⟩ := allowed
  have degree := congrArg (degreeAtZero pos) hd
  simp [eqn,hu,degreeAtZero_j] at degree
  change (k.val:ℤ) * (CongruenceSubgroup.Gamma0 N).index + 3 * degreeAtZero pos (openDivisor pos.ne' h)
    = 3 * degreeAtZero pos D at degree
  have dvd : (3:ℤ) ∣ (k.val:ℤ) * (CongruenceSubgroup.Gamma0 N).index :=
    ⟨degreeAtZero pos D - degreeAtZero pos (openDivisor pos.ne' h),by linarith⟩
  have prod : 3 ∣ k.val*(CongruenceSubgroup.Gamma0 N).index := by exact_mod_cast dvd
  have small := ((by decide : Nat.Prime 3).dvd_mul.mp prod).resolve_right index
  have zk : k.val = 0 := by have := ZMod.val_lt k; omega
  exact ⟨u,h,hu,by simpa only [zk,zero_nsmul,add_zero] using eqn⟩

/-- At every level divisible by nine, the kernel lemma gives the required
cube factorization for every Euler pattern realized by a rational modular unit. -/
theorem splits_nine_of_realized {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N) (f : Functions N)
    (allowed : Allowed (openDivisor pos.ne') 3 f) (mem : rationalFourierPattern 3 N f ∈ realized pos) :
    Splits (openDivisor pos.ne') 3 f := by
  obtain ⟨u,hu,hg,zero⟩ := subtract_unit pos f allowed mem
  let g := f-u
  have nz : g.toMul.val.val ≠ 0 := fun e ↦ g.toMul.ne_zero (Subtype.ext e)
  obtain ⟨c,v,h,nc,nh,zv,fac⟩ := modular_unit_factorization_of_zero_pattern pos nine g.toMul.val nz
    ((openDivisor_multiple_iff pos.ne' g 3).mp hg) zero
  let C : Functions N := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom (Units.mk0 c nc))
  let H : Functions N := Additive.ofMul (Units.mk0 h nh)
  have zc : openDivisor pos.ne' C = 0 := rational_constant_open_divisor pos _
  have feq : f-u = C + v + 3 • H := by
    apply Additive.toMul.injective
    exact Units.ext fac
  refine ⟨u+C+v,H,by simp [hu,zc,zv],?_⟩
  rw [sub_eq_iff_eq_add.mp feq]
  abel

end OggCES.J0.TernaryUnits
