import OggCES.GammaZeroRationalFixed
import OggCES.OddTowerRoots

/-! Normalization of an arithmetic modular radical by one actual nonzero
Fourier coefficient, and descent of the normalized root to ℚ(j,j_N). -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open CongruenceSubgroup

private theorem constant_ratio {n : ℕ} (hn : 0 < n) {x y : PuiseuxAmbient}
    (nx : x ≠ 0) (eqn : y^n=x^n) : ∃ b : ℂ, b^n=1 ∧ y = HahnSeries.C b * x := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have unit : (y/x)^n=1 := by rw [div_pow,eqn,div_self (pow_ne_zero _ nx)]
  have prim := RationalTranslation.phase_primitive hn
  have p : IsPrimitiveRoot (HahnSeries.C (RationalTranslation.phase n) : PuiseuxAmbient) n :=
    prim.map_of_injective (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective
  obtain ⟨k,_,e⟩ := p.eq_pow_of_pow_eq_one unit
  refine ⟨_,(pow_right_comm _ k n).trans (by rw [prim.pow_eq_one,one_pow]),?_⟩
  rw [map_pow,e,div_mul_cancel₀ _ nx]

private theorem act_constant (σ : ℂ ≃+* ℂ) (c : ℂ) :
    coefficientEquiv σ (HahnSeries.C c) = HahnSeries.C (σ c) := by
  exact HahnSeries.map_single (Γ := ℚ) (a := 0) (r := c) σ.toRingHom.toZeroHom

/-- A Γ₀(N)-invariant radical of a rational modular function is itself
rational after dividing by one nonzero coefficient. Its removed scalar
has rational nonzero n-th power. No character or reciprocity assumption is used. -/
theorem rational_radical_up_to_scalar {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (x : tower)
    (nx : x ≠ 0) (fixed : x ∈ slashFixed (Gamma0 N)) (z : IntegralFourier.jField N)
    (power : (rationalFixedEmbedding N z).val = x^n) :
    ∃ b : IntegralFourier.jField N, ∃ c : ℚ, c ≠ 0 ∧
      z.val = algebraMap ℚ IntegralFourier.K c * b.val^n := by
  have nx' : x.val ≠ 0 := fun eqn ↦ nx (Subtype.ext eqn)
  let i := x.val.order
  let a : algebraicConstants := ⟨x.val.coeff i,mem_algebraicClosure_iff.mpr (tower_algebraic_coefficients x i)⟩
  have na : (a:ℂ) ≠ 0 := by
    simpa only [a,i,← HahnSeries.leadingCoeff_eq] using HahnSeries.leadingCoeff_ne_zero.mpr nx'
  let A := (constantGenerator a).value
  let y := x/A
  have memA : A ∈ slashFixed (Gamma0 N) := fun g _ ↦ constant_mem_levelOne a g trivial
  have memY : y ∈ slashFixed (Gamma0 N) := (slashFixed (Gamma0 N)).div_mem fixed memA
  have raised := ((gammaZero_rational_fixed hN (x^n)).mpr ⟨z,power⟩).2
  have covariance (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
      ∃ d : ℂ, d^n=1 ∧ coefficientEquiv (complexLift σ).toRingEquiv x.val = HahnSeries.C d*x.val ∧
        ((σ a : algebraicConstants) : ℂ) = d*(a:ℂ) := by
    let s := coefficientEquiv (complexLift σ).toRingEquiv
    have pow : (s x.val)^n=x.val^n := by
      rw [← map_pow]
      exact raised σ
    obtain ⟨d,unit,eqn⟩ := constant_ratio hn nx' pow
    refine ⟨d,unit,eqn,?_⟩
    have e := congrArg (fun v : PuiseuxAmbient ↦ v.coeff i) eqn
    change complexLift σ (x.val.coeff i) = _ at e
    rw [← complexLift_agrees σ a]
    exact e.trans HahnSeries.coeff_single_zero_mul
  have inv (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
      coefficientEquiv (complexLift σ).toRingEquiv y.val = y.val := by
    obtain ⟨d,unit,eqn,co⟩ := covariance σ
    have nd : d ≠ 0 := fun zero ↦ one_ne_zero ((unit.symm.trans <| by rw [zero,zero_pow hn.ne']))
    change coefficientEquiv _ (x.val/A.val) = x.val/A.val
    have cs : (complexLift σ).toRingEquiv (a:ℂ) = d*(a:ℂ) := (complexLift_agrees σ a).trans co
    rw [show A.val = HahnSeries.C (a:ℂ) from constantGenerator_val a,map_div₀,eqn,
      act_constant,cs,map_mul]
    exact mul_div_mul_left _ _ ((map_ne_zero HahnSeries.C).mpr nd)
  obtain ⟨b,eb⟩ := (gammaZero_rational_fixed hN y).mp ⟨memY,inv⟩
  have rat : ∃ q : ℚ, algebraMap ℚ algebraicConstants q = a^n := by
    let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
    let _ : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) _).mpr
    intro σ
    obtain ⟨d,unit,_,co⟩ := covariance σ
    apply Subtype.ext
    change ((σ (a^n) : algebraicConstants) : ℂ) = (a:ℂ)^n
    rw [map_pow]
    change ((σ a : algebraicConstants):ℂ)^n = (a:ℂ)^n
    rw [co,mul_pow,unit,one_mul]
  obtain ⟨c,hc⟩ := rat
  have eqc : (c:ℂ) = (a:ℂ)^n := congrArg algebraicConstants.val hc
  have cn : c ≠ 0 := fun zero ↦ pow_ne_zero n na (eqc.symm.trans (by rw [zero,Rat.cast_zero]))
  refine ⟨b,c,cn,?_⟩
  have ca : (c:tower) = A^n := by
    apply Subtype.ext
    change (tower.subtype (c:tower)) = A.val^n
    rw [map_ratCast,show A.val = HahnSeries.C (a:ℂ) from constantGenerator_val a,← map_pow,← eqc,map_ratCast]
  have e : z = (c : IntegralFourier.jField N)*b^n := by
    apply (rationalFixedEmbedding N).injective
    apply Subtype.ext
    rw [map_mul,map_pow,map_ratCast]
    change (rationalFixedEmbedding N z).val = ((slashFixed (Gamma0 N)).subtype (c : slashFixed (Gamma0 N))) *
      (rationalFixedEmbedding N b).val^n
    rw [power,eb,map_ratCast,ca,← mul_pow]
    apply congrArg (·^n)
    change x = A*(x/A)
    have nzA : A ≠ 0 := fun zero ↦ na (HahnSeries.C_injective ((constantGenerator_val a).symm.trans
      ((congrArg Subtype.val zero).trans (map_zero HahnSeries.C).symm)))
    rw [mul_comm,div_mul_cancel₀ _ nzA]
  exact congrArg (IntegralFourier.jField N).subtype e

end OggCES.J0.CongruenceFourier
