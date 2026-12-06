import OggCES.CubicInertRationalFactors
import OggCES.CubicInertInteriorOrder
import OggCES.CubicSupportedNormInert

/-! # Descent of supported cubic Kummer functions through an inert prime -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CongruenceSubgroup CubicCharacter IntegralFourier FourierDivisor LargePrime PadicDisc TernaryUnits

/-- At every prime r congruent to two modulo three and exactly dividing
the level, a rational Kummer function supported on the multiples of r
is a degeneracy pullback times a cube of a rational upper-level function. -/
theorem supported_descent_at_inert_prime {r M : ℕ} (pr : r.Prime) (inert : r%3=2)
    (mp : 0 < M) (cop : r.Coprime M) (f : Functions (r*M))
    (allowed : Allowed (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f)
    (support : ∀ n>0, ¬r∣n → rationalFourierPattern 3 (r*M) f n=0) :
    ∃ (v : Functions M) (h : Functions (r*M)), InteriorMultiple 3 v ∧
      f.toMul.val=degeneracy pr.ne_zero (dvd_refl (r*M)) v.toMul.val*h.toMul.val^3 ∧
      ∀ n, rationalFourierPattern 3 (r*M) f n=patternB r (rationalFourierPattern 3 M v) n := by
  let : Fact r.Prime := ⟨pr⟩
  let x := towerDivide pr.pos (fieldEmbedding (r*M) f.toMul.val)
  have nx : x≠0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr f.toMul.ne_zero)
  have nz : f.toMul.val.val≠0 := fun z => f.toMul.ne_zero (Subtype.ext z)
  obtain ⟨upper,rat,root⟩ := supported_parabolic_data CDT.WeakFields.integerCDT mp pr.pos f.toMul.val nz
    ((openDivisor_multiple_iff _ f 3).mp allowed) support
  obtain ⟨V,b,nV,nb,fac,Vfix,bfix,Vr,br⟩ := rational_cube_factors_at_inert_prime inert mp cop x nx upper
    (fun σ => Subtype.ext (rat σ)) root
  obtain ⟨v,ev⟩ := (gammaZero_rational_fixed mp V).mp ⟨Vfix,fun σ => congrArg Subtype.val (Vr σ)⟩
  obtain ⟨h,eh⟩ := (gammaZero_rational_fixed (Nat.mul_pos pr.pos mp) (towerMultiply pr.pos b)).mp
    ⟨multiply_fixed pr.pos bfix,fun σ => congrArg Subtype.val ((galois_multiply pr.pos σ b).trans (congrArg _ (br σ)))⟩
  have nv : v≠0 := fun z => nV (ev.symm.trans (by rw [z,map_zero]; rfl))
  have nh : h≠0 := fun z => ((map_ne_zero (towerMultiply pr.pos)).mpr nb)
    (eh.symm.trans (by rw [z,map_zero]; rfl))
  let v' : Functions M := .ofMul (Units.mk0 v nv)
  let h' : Functions (r*M) := .ofMul (Units.mk0 h nh)
  have rep : x=fieldEmbedding M v'.toMul.val*b^3 := by
    change x=(rationalFixedEmbedding M v).val*b^3
    rwa [ev]
  have eqn : f.toMul.val=degeneracy pr.ne_zero (dvd_refl (r*M)) v*h^3 := by
    apply (fieldEmbedding (r*M)).injective
    have z := congrArg (towerMultiply pr.pos) fac
    change towerMultiply pr.pos (towerDivide pr.pos (fieldEmbedding (r*M) f.toMul.val)) = _ at z
    rw [towerMultiply_divide,map_mul,map_pow,← ev,multiply_degeneracy pr.pos (dvd_refl (r*M)),← eh] at z
    rw [map_mul,map_pow]
    exact z
  refine ⟨v',h',lower_interior pr.pos f v' b nb rep (interior_of_open (Nat.mul_pos pr.pos mp) f allowed),eqn,?_⟩
  let δ : Functions M →+ Functions (r*M) := (Units.map (degeneracy pr.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
  have parts : f=δ v'+3 • h' := Additive.toMul.injective (Units.ext eqn)
  intro n
  rw [parts,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,show ((3:ℕ):ZMod 3)=0 from by decide,zero_mul,add_zero]
  exact pattern_of_dilation 3 pr.ne_zero _ v' (δ v') rfl n

/-- If the lower level still has an inert divisor, its unit factorization
suffices for every supported upper function, even when the degeneracy
degree r+1 is divisible by three. -/
theorem supported_splits_at_inert_prime {r M s : ℕ} (pr : r.Prime) (inert : r%3=2)
    (mp : 0 < M) (cop : r.Coprime M) (div : s∣M) (res : (s:ZMod 3)=2)
    (lower : OggCES.UnitFactorization (openDivisor mp.ne') 3) (f : Functions (r*M))
    (allowed : Allowed (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f)
    (support : ∀ n>0, ¬r∣n → rationalFourierPattern 3 (r*M) f n=0) :
    Splits (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f := by
  let np := Nat.mul_pos pr.pos mp
  obtain ⟨v,h,inside,eqn,_⟩ := supported_descent_at_inert_prime pr inert mp cop f allowed support
  obtain ⟨D,ord⟩ := (open_iff_interior_inert mp div res v).mpr inside
  obtain ⟨u,k,unit,fac⟩ := lower v D ord
  let δ := (Units.map (degeneracy pr.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
  have parts : f=δ v+3 • h := Additive.toMul.injective (Units.ext eqn)
  refine ⟨δ u,δ k+h,?_,?_⟩
  · change openDivisor np.ne' ((Units.map (degeneracy pr.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive u) = 0
    rw [Degeneracy.pull_principal mp.ne' np.ne',unit,map_zero]
  · rw [parts,fac,map_add,map_nsmul,nsmul_add,add_assoc]

/-- Rational upper- and lower-level factors at an odd inert prime. -/
theorem inert_supported_descent {r M : ℕ} (pr : r.Prime) (large : 5≤r) (inert : r%3=2)
    (mp : 0 < M) (cop : r.Coprime M) (f : Functions (r*M))
    (allowed : Allowed (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f)
    (support : ∀ n>0, ¬r∣n → rationalFourierPattern 3 (r*M) f n=0) :
    ∃ (v : Functions M) (h : Functions (r*M)), InteriorMultiple 3 v ∧
      f.toMul.val=degeneracy pr.ne_zero (dvd_refl (r*M)) v.toMul.val*h.toMul.val^3 ∧
      ∀ n, rationalFourierPattern 3 (r*M) f n=patternB r (rationalFourierPattern 3 M v) n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  exact supported_descent_at_inert_prime pr inert mp cop f allowed support

/-- Modular-unit descent at an odd inert prime. -/
theorem inert_supported_splits {r M s : ℕ} (pr : r.Prime) (large : 5≤r) (inert : r%3=2)
    (mp : 0 < M) (cop : r.Coprime M) (div : s∣M) (res : (s:ZMod 3)=2)
    (lower : OggCES.UnitFactorization (openDivisor mp.ne') 3) (f : Functions (r*M))
    (allowed : Allowed (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f)
    (support : ∀ n>0, ¬r∣n → rationalFourierPattern 3 (r*M) f n=0) :
    Splits (openDivisor (Nat.mul_pos pr.pos mp).ne') 3 f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  exact supported_splits_at_inert_prime pr inert mp cop div res lower f allowed support

end OggCES.J0.CubicDescent

