import OggCES.GammaOneLocalRootBounds
import OggCES.GammaOneYangResiduePatterns

/-! # Local unit factors of the twelfth-power Yang correction -/

noncomputable section

namespace OggCES.J1.Yang

open ModularCurve OggCES.J0 OggCES.J1.Cuspidal PowerSeries

/-- The integral unit in the width-one Yang expansion commutes with multiplying
all signed exponents by a natural number. -/
theorem integerUnit_scale (N k : ℕ) (m : ℕ → ℤ) :
    integerUnit N (fun i ↦ (k:ℤ)*m i) = (integerUnit N m)^k := by
  apply Units.ext
  simp only [integerUnit_val, Units.val_pow_eq_pow_val]
  rw [← EulerRoot.product_nsmul]
  apply congrArg EulerRoot.product
  funext j
  simp only [exponents, Finset.sum_apply]
  change (∑ i ∈ indices N, ((k:ℤ)*m i) • (residueExponent N i j)) =
    k • (∑ i ∈ indices N, (m i) • (residueExponent N i j))
  simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_id, Finset.mul_sum, mul_assoc]

private def integralLocalUnit (q N : ℕ) [Fact q.Prime] (m : ℕ → ℤ) : (Weierstrass.Series q)ˣ :=
  Units.map (map (Int.castRingHom ℤ_[q])).toMonoidHom (integerUnit N m)

private def normalUnit (q N : ℕ) [Fact q.Prime] : (x1FunctionField N)ˣ →* (Weierstrass.Series q)ˣ :=
  Weierstrass.unitPart.comp (Units.map ((IntegralFourier.specialize ℤ_[q]).comp (Fourier.fraction N)).toMonoidHom)

private theorem normalUnit_yang (q N : ℕ) [Fact q.Prime] [NeZero N] (odd : Odd N)
    (m : ℕ → ℤ) (lattice : YangLattice N m) :
    normalUnit q N (rationalFunction N odd m lattice) = integralLocalUnit q N m := by
  apply Units.ext
  apply Weierstrass.unitPart_of_laurent (infinityOrder N m) (integerUnit N m) (by simp)
  refine ⟨1,1,one_ne_zero,one_ne_zero,?_⟩
  rw [div_self',one_mul]
  apply Units.ext
  change IntegralFourier.specialize ℤ_[q] (Fourier.fraction N (rationalFunction N odd m lattice).val) = _
  rw [fraction_rationalFunction]
  simp [fourierFraction,RationalUnit.integralFraction,Weierstrass.parameter,Weierstrass.seriesUnit]

private theorem integralLocalUnit_zero (q N : ℕ) [Fact q.Prime] (m : ℕ → ℤ) :
    constantCoeff (integralLocalUnit q N m).val = 1 := by
  change (Int.castRingHom ℤ_[q]) (constantCoeff (integerUnit N m).val) = 1
  rw [integerUnit_val, EulerRoot.constantCoeff_product, map_one]

/-- At every residue prime the corrected rational radicand has an invariant
factor times a (k*ℓ)-th power. The unscaled Yang exponents need not themselves
give a modular function. -/
theorem scaled_translation_factors {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] (odd : Odd N)
    (k : ℕ) (f : (x1FunctionField N)ˣ) (m : ℕ → ℤ)
    (lattice : YangLattice N (fun i ↦ (k:ℤ)*m i))
    (off : ∀ j, ¬N ∣ j+1 → Fourier.pattern N ℓ (.ofMul f) (j+1) = (exponents N m j : ZMod ℓ)) :
    TranslationFactors N (k*ℓ) N (NeZero.ne N)
      (f^k / rationalFunction N odd (fun i ↦ (k:ℤ)*m i) lattice) := by
  intro q prime
  let Z := normalUnit q N f
  let U := integralLocalUnit q N m
  let V := Z / U
  have eqn : V.val*U.val = Z.val := congrArg Units.val (div_mul_cancel Z U)
  have z0 : constantCoeff Z.val = 1 := Weierstrass.constant_unitPart (localFourierUnit N q f)
  have u0 : constantCoeff U.val = 1 := integralLocalUnit_zero q N m
  have v0 : constantCoeff V.val = 1 := by
    simpa only [map_mul,u0,mul_one,z0] using congrArg constantCoeff eqn
  have factors : ∃ B H : Weierstrass.Series q, constantCoeff H = 1 ∧
      V.val = expand N (NeZero.ne N) B * H^ℓ := by
    by_cases same : q = ℓ
    · subst ℓ
      apply Exists.elim (EulerRoot.padic_factor_of_supported_pattern q N (NeZero.ne N) V.val v0 ?_)
      · rintro B ⟨H,_,h0,e⟩
        exact ⟨B,H,h0,e⟩
      intro j away
      have pe := congrFun (EulerRoot.pattern_mul q V.val U.val v0 u0) (j+1)
      rw [eqn] at pe
      have pu : EulerRoot.pattern q U.val (j+1) = (exponents N m j : ZMod q) := by
        change EulerRoot.pattern q (map (Int.castRingHom ℤ_[q]) (integerUnit N m).val) (j+1) = _
        rw [integerUnit_val, product_pattern_succ]
      have pz : EulerRoot.pattern q Z.val (j+1) = (exponents N m j : ZMod q) := off j away
      simp only [Pi.add_apply, pz, pu] at pe
      exact add_right_cancel (show EulerRoot.pattern q V.val (j+1) + (exponents N m j : ZMod q) =
        0 + (exponents N m j : ZMod q) by simpa only [zero_add] using pe.symm)
    · have unit : IsUnit (ℓ : ℤ_[q]) := PadicInt.isUnit_iff.mpr
        (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes prime.out (Fact.out : ℓ.Prime)).mpr same))
      obtain ⟨H,h0,hpow⟩ := LocalRoot.exists_root_of_isUnit ℓ (Fact.out : ℓ.Prime).pos unit V.val v0
      exact ⟨1,H.val,h0,by rw [map_one,one_mul,hpow]⟩
  obtain ⟨B,H,h0,dec⟩ := factors
  refine ⟨B^k,H,h0,?_⟩
  have un : integralLocalUnit q N (fun i ↦ (k:ℤ)*m i) = U^k :=
    (congrArg (Units.map (map (Int.castRingHom ℤ_[q])).toMonoidHom) (integerUnit_scale N k m)).trans
      (map_pow _ _ _)
  change (normalUnit q N (f^k / rationalFunction N odd _ lattice)).val = _
  rw [map_div,map_pow,normalUnit_yang,un,← div_pow]
  change V.val^k = _
  rw [dec,mul_pow,map_pow,← pow_mul,Nat.mul_comm ℓ k]

end OggCES.J1.Yang
