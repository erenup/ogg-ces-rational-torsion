import OggCES.ParabolicFieldNorm
import OggCES.RamifiedCubicKernel
import OggCES.DeepCubicKernel

/-! # Norm descent of a modular function with supported Euler exponents

The lower function is an explicit Bézout power of the genuine rational
field norm. Pushforward of the principal divisor gives divisibility at
every closed point of the lower rational open curve. -/

noncomputable section
namespace OggCES.J0.ParabolicNorm
open CongruenceFourier CubicCharacter IntegralFourier FourierDivisor LargePrime PadicDisc

/-- Lemma N for coarse-divisor divisibility and Euler pattern supported on r.
It holds for every prime ℓ coprime to the degree of the dilation projection. -/
theorem descend_supported {M r ℓ : ℕ} [Fact ℓ.Prime] (hm : 0 < M) (hr : r.Prime)
    (cop : (indexAt M r).Coprime ℓ) (f : Functions (r*M))
    (divisor : Allowed (openDivisor (Nat.mul_pos hr.pos hm).ne') ℓ f)
    (support : ∀ m > 0, ¬r ∣ m → rationalFourierPattern ℓ (r*M) f m = 0) :
    ∃ v : Functions M, Allowed (openDivisor hm.ne') ℓ v ∧ ∃ y : tower,
      y^ℓ = fieldEmbedding (r*M) (f.toMul.val / degeneracy hr.ne_zero (dvd_refl (r*M)) v.toMul.val) := by
  let _ : Fact r.Prime := ⟨hr⟩
  let a := (indexAt M r).gcdA ℓ
  let w := fieldNorm hm hr f
  let v := a • w
  have low : Allowed (openDivisor hm.ne') ℓ v := by
    obtain ⟨D,eqn⟩ := divisor
    refine ⟨a • BadHecke.pushDivisor (r:=r) hm D,?_⟩
    change openDivisor hm.ne' (a • fieldNorm hm hr f) = _
    rw [map_zsmul,fieldNorm_divisor,eqn,map_nsmul,smul_comm]
  let φ := Units.map (fieldEmbedding M).toMonoidHom
  let x := dividedUnit hr.pos f
  let π := QuotientGroup.mk' (powMonoidHom ℓ : towerˣ →* towerˣ).range
  have cls : (↑x : Units.ModPow tower ℓ) = (↑(φ v.toMul) : Units.ModPow tower ℓ) := by
    change π x = π (φ (w.toMul^a))
    rw [map_zpow,map_zpow]
    have eqn : π (φ w.toMul) = (π x)^(indexAt M r) := norm_class hm hr f divisor support
    rw [eqn]
    exact (recover_class cop (π x)).symm
  obtain ⟨z,hz⟩ := Units.ModPow.mk_eq_mk_iff.mp cls
  have pow := congrArg Units.val hz
  change towerDivide hr.pos (rationalFixedEmbedding (r*M) f.toMul.val).val =
    (rationalFixedEmbedding M v.toMul.val).val*z.val^ℓ at pow
  have nf : f.toMul.val.val ≠ 0 := fun e ↦ f.toMul.ne_zero (Subtype.ext e)
  exact ⟨v,low,towerMultiply hr.pos z.val,(pull_root_of_divided_factor hr.pos nf pow).symm⟩

/-- The cubic refinement away from levels divisible by nine, with the
lower rational function already known to have divisible coarse divisor. -/
theorem descend_cubic_away_from_nine {M r : ℕ} (hm : 0 < M) (hr : r.Prime)
    (cop : (indexAt M r).Coprime 3) (depth : ¬9 ∣ r*M) (f : Functions (r*M))
    (divisor : Allowed (openDivisor (Nat.mul_pos hr.pos hm).ne') 3 f)
    (support : ∀ m > 0, ¬r ∣ m → rationalFourierPattern 3 (r*M) f m = 0) :
    ∃ v : Functions M, Allowed (openDivisor hm.ne') 3 v ∧
      ∃ (i k : ZMod 3) (c : ℚ) (h : jField (r*M)),
        (¬3 ∣ r*M → i=0) ∧ c≠0 ∧ h≠0 ∧
        f.toMul.val = (c:jField (r*M))*etaFactor (r*M) (Nat.mul_pos hr.pos hm)^i.val*
          rationalJ (r*M)^k.val*degeneracy hr.ne_zero (dvd_refl (r*M)) v.toMul.val*h^3 := by
  obtain ⟨v,hv,rad⟩ := descend_supported hm hr cop f divisor support
  let V := degeneracy hr.ne_zero (dvd_refl (r*M)) v.toMul.val
  have nv : V ≠ 0 := (map_ne_zero _).mpr v.toMul.ne_zero
  obtain ⟨i,k,c,h,di,nc,nh,eqn⟩ := kernel_away_from_nine (Nat.mul_pos hr.pos hm) depth
    (f.toMul.val/V) (div_ne_zero f.toMul.ne_zero nv) rad
  exact ⟨v,hv,i,k,c,h,di,nc,nh,((div_eq_iff nv).mp eqn).trans (by ring)⟩

end OggCES.J0.ParabolicNorm
