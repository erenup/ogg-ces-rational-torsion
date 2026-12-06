import OggCES.TernaryTowerCubePattern

/-! # Cubes in the congruence tower at levels divisible by nine -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier CubicCharacter CongruenceFourier FourierDivisor PadicDisc LargePrime

/-- Pulling back a function by z ↦ sz substitutes q^s into its
normalized Euler pattern, including for composite dilation factors. -/
theorem pattern_of_dilation (p : ℕ) [Fact p.Prime] {M N s : ℕ} (sp : s ≠ 0) (lev : s*M ∣ N)
    (w : Functions M) (v : Functions N) (val : v.toMul.val = degeneracy sp lev w.toMul.val) (n : ℕ) :
    rationalFourierPattern p N v n = patternB s (rationalFourierPattern p M w) n := by
  let E (L : ℕ) := (padic p).comp (fourier L)
  have hp : (E N v).toMul = Units.map (Weierstrass.expandFrac p s sp).toMonoidHom (E M w).toMul := by
    apply Units.ext
    change specialize ℤ_[p] v.toMul.val.val = _
    rw [val]
    exact specialize_substitute p s sp _
  change EulerRoot.pattern p (Weierstrass.unitPart (E N v).toMul).val n = _
  rw [hp,Weierstrass.unitPart_expand]
  exact congrFun (EulerRoot.pattern_expand p s sp _ (Weierstrass.constant_unitPart (E M w).toMul)) n

/-- Substituting q^s into the rational cubic eta unit preserves its zero
Euler pattern. Here s can be any positive divisor allowed by the level. -/
theorem dilatedEtaCube_pattern {N s : ℕ} (sp : 0<s) (lev : s*3 ∣ N) (v : Functions N)
    (val : v.toMul.val = dilatedEtaCube sp lev) : rationalFourierPattern 3 N v = 0 := by
  obtain ⟨w,hw,_⟩ := rationalEtaCube_modular_unit (N:=3) (by decide) dvd_rfl
  have pw := etaCube_pattern (by decide : 0<3) dvd_rfl w hw
  have eqn : v.toMul.val = degeneracy sp.ne' lev w.toMul.val := by
    rw [val,dilatedEtaCube,show etaCubeThree = w.toMul.val from hw.symm]
  funext n
  rw [pattern_of_dilation 3 sp.ne' lev w v eqn,pw]
  simp [patternB]

/-- K9 gives both a rational factorization and a vanishing Euler pattern
for a rational function admitting a cube root anywhere in the full tower. -/
theorem tower_cube_at_nine {N : ℕ} (pos : 0<N) (nine : 9 ∣ N) (f : Functions N)
    (root : ∃ x : tower, x^3 = fieldEmbedding N f.toMul.val) :
    Splits (openDivisor pos.ne') 3 f ∧ rationalFourierPattern 3 N f = 0 := by
  obtain ⟨i,k,c,h,nc,nh,fac⟩ := kernel_nine pos nine f.toMul.val f.toMul.ne_zero root
  have lev := (by decide : 3 ∣ 9).trans nine
  obtain ⟨u,hu,zu⟩ := rationalEtaCube_modular_unit pos lev
  obtain ⟨v,hv,zv⟩ := dilatedEtaCube_modular_unit pos (cubicDilation_pos N) (cubicDilation_level pos nine)
  let C : Functions N := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom (Units.mk0 c nc))
  let H : Functions N := Additive.ofMul (Units.mk0 h nh)
  have eqn : f = C + i.val • u + k.val • v + 3 • H := by
    apply Additive.toMul.injective
    apply Units.ext
    change f.toMul.val = (c:jField N)*u.toMul.val^i.val*v.toMul.val^k.val*h^3
    rwa [hu,hv]
  constructor
  · have zc : openDivisor pos.ne' C = 0 := rational_constant_open_divisor pos (Units.mk0 c nc)
    exact ⟨C + i.val • u + k.val • v,H,by simp [zc,zu,zv],eqn⟩
  · have pc : rationalFourierPattern 3 N C =0 := rational_constant_pattern 3 N _
    rw [eqn,map_add,map_add,map_add,map_nsmul,map_nsmul,map_nsmul,pc,
      etaCube_pattern pos lev u hu,dilatedEtaCube_pattern _ _ v hv]
    ext n
    simp [nsmul_eq_mul,show (3:ZMod 3)=0 from by decide]

/-- For functions with triple open divisor, the vanishing of the rational
Euler pattern is equivalent to the existence of a cubic radical in the tower
at every positive level. -/
theorem tower_cube_iff_zero {N : ℕ} (pos : 0<N) (f : Functions N) (hf : Allowed (openDivisor pos.ne') 3 f) :
    (∃ x : tower, x^3 = fieldEmbedding N f.toMul.val) ↔ rationalFourierPattern 3 N f = 0 := by
  constructor
  · intro root
    by_cases nine : 9 ∣ N
    · exact (tower_cube_at_nine pos nine f root).2
    · exact tower_cube_pattern pos nine f root
  · exact ordinary_tower_root_of_integerCDT CDT.WeakFields.integerCDT pos f.toMul.val (fun e ↦ f.toMul.ne_zero (Subtype.ext e))
      ((openDivisor_multiple_iff pos.ne' f 3).mp hf)

end OggCES.J0.TernaryUnits
