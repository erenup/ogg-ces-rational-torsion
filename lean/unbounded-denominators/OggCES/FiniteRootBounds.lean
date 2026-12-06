module

public import OggCES.CuspBranchAtWidth
public import OggCES.PlaneFractionModularity

/-! Applications of the two bounded-denominator arguments to actual analytic
radicals, their finite-index stabilizers, and their constructed cusp parameters. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries Filter Function UpperHalfPlane ModularForm TraceCongruence LaurentEvaluation
open scoped Polynomial NumberField Topology MatrixGroups

/-- Data of a chosen meromorphic radical and its finite-index modular group.
The parameter at infinity is extracted from its meromorphic cusp data. -/
structure CuspRoot (n : ℕ) (f : ℂ → ℂ) where
  root : ℂ → ℂ
  normal : MeromorphicNFOn root {z | 0 < z.im}
  power : ∀ z : ℍ, root^n =ᶠ[𝓝[≠] (z:ℂ)] f
  nonzero : ∃ z : ℍ, root z ≠ 0
  group : Subgroup SL(2,ℤ)
  finiteIndex : group.FiniteIndex
  invariant : ∀ g ∈ group, ∀ z : ℍ, root ((g • z : ℍ):ℂ) = root z
  cusps : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w ((fun z : ℍ ↦ root z) ∣[(0:ℤ)] g)
  width : ℕ
  width_pos : 0 < width
  germ : ℂ → ℂ
  meromorphic_germ : MeromorphicAt germ 0
  at_infinity : ∀ z : ℍ, root z = germ (Periodic.qParam width z)

theorem root_with_width {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} (root : LargePrime.AnalyticRoot n f)
    (base : IsCongruenceMeromorphicFunction fun z : ℍ ↦ f z)
    (regular : ∃ z : ℍ, AnalyticAt ℂ f (z:ℂ) ∧ f z ≠ 0) : Nonempty (CuspRoot n f) := by
  obtain ⟨R,nr,pow⟩ := root
  obtain ⟨z,hf,nf⟩ := regular
  have nrp : MeromorphicNFOn (R^n) {z | 0 < z.im} := by simpa only [zpow_natCast] using nr.zpow (n := (n:ℤ))
  have value := (((nrp z.im_pos).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hf.meromorphicNFAt).mp (pow z z.im_pos)).eq_of_nhds
  have nz : ∃ v : ℍ, R v ≠ 0 := ⟨z,fun h ↦ nf (by simpa [Pi.pow_apply,h,hn.ne'] using value.symm)⟩
  obtain ⟨⟨m,hm,inv⟩,_,cs⟩ := base
  let Γ := CongruenceSubgroup.Gamma m
  let _ : NeZero m := ⟨hm.ne'⟩
  let pp (z : ℍ) := pow z z.im_pos
  obtain ⟨χ,trans,fi,_⟩ := meromorphicRoot_character (Γ := Γ) hn nr pp nz
    (fun g z ↦ by simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using congrFun (inv g.val g.property) z)
  let H := χ.ker.map Γ.subtype
  have hi : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.finiteIndex_iff.mp fi) (Subgroup.finiteIndex_iff.mp inferInstance)
  have ri : ∀ g ∈ H, ∀ z : ℍ, R ((g • z : ℍ):ℂ) = R z := by
    rintro _ ⟨g,hg,rfl⟩ z
    simpa [show χ g = 1 from hg] using trans g z
  have cusps := meromorphicRoot_at_all_cusps hn nr pp hi ri cs
  obtain ⟨w,hw,h⟩ := cusps 1
  rw [SlashAction.slash_one] at h
  obtain ⟨Y,mer,period⟩ := h
  exact ⟨⟨R,nr,pp,nz,H,hi,ri,cusps,w,hw,Y,mer,period⟩⟩

theorem regular_points {N r : ℕ} (hn : 0 < N) (hr : 0 < r) {F U : ℂ → ℂ} {A B : ℂ[X][X]}
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    {b : ℤ} {c : ℚ} (nc : c ≠ 0) (hu : AnalyticAt ℂ U 0) (u₀ : U 0 = 1)
    (cusp : (fun q ↦ F (Periodic.invQParam 1 q)) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q) :
    ∃ z : ℍ, (AnalyticAt ℂ F (z:ℂ) ∧ F z ≠ 0) ∧
      AnalyticAt ℂ (LargePrime.quotientOfTranslate r F) (z:ℂ) ∧ LargePrime.quotientOfTranslate r F z ≠ 0 := by
  obtain ⟨an,bn⟩ := plane_nonzero hn repr nc hu u₀ cusp
  let ζ := RationalTranslation.phase r
  have nz : ζ ≠ 0 := (RationalTranslation.phase_primitive hr).ne_zero hr.ne'
  have hi : ∀ᶠ q in 𝓝[≠] (0:ℂ), U q ≠ 0 :=
    (hu.continuousAt.eventually_ne (u₀ ▸ one_ne_zero)).filter_mono nhdsWithin_le_nhds
  have hp : Tendsto (fun q : ℂ ↦ ζ*q) (𝓝[≠] 0) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · conv_rhs => rw [← mul_zero ζ]
      exact (continuousAt_const.mul continuousAt_id : ContinuousAt (fun q : ℂ ↦ ζ*q) 0).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact mul_ne_zero nz hq
  obtain ⟨ordinary,translated⟩ := plane_cusp_at_width hn nc repr cusp (w := 1) one_pos hr
  have places : ∀ᶠ q in 𝓝[≠] (0:ℂ), let z := ofComplex (Periodic.invQParam 1 q)
      (AnalyticAt ℂ F (z:ℂ) ∧ F z ≠ 0) ∧ AnalyticAt ℂ (LargePrime.quotientOfTranslate r F) (z:ℂ) ∧
        LargePrime.quotientOfTranslate r F z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,ordinary,translated,hi,hp.eventually hi,
      regular_near_width hn (w := 1) one_pos hr repr an bn] with q nq e1 e2 h1 h2 reg
    have f1 : F (ofComplex (Periodic.invQParam 1 q)) = q^b*(c:ℂ)*U q := by
      simpa only [Nat.cast_one,one_mul,pow_one,cuspFunction,Periodic.cuspFunction_eq_of_ne_zero _ _ nq,comp_apply] using e1
    have f2 : LargePrime.quotientOfTranslate r F (ofComplex (Periodic.invQParam 1 q)) = ζ^b*(U (ζ*q)/U q) := by
      simpa only [Nat.cast_one,pow_one,cuspFunction,Periodic.cuspFunction_eq_of_ne_zero _ _ nq,comp_apply] using e2
    simp only [Nat.cast_one] at reg
    exact ⟨⟨reg.1,f1 ▸ mul_ne_zero (mul_ne_zero (zpow_ne_zero _ nq) (Rat.cast_ne_zero.mpr nc)) h1⟩,
      reg.2,f2 ▸ mul_ne_zero (zpow_ne_zero b nz) (div_ne_zero h2 h1)⟩
  obtain ⟨q,hq⟩ := places.exists
  exact ⟨_,hq⟩

/-- The original and translated analytic roots have finite-index invariance,
cusp parameters at every cusp, and the uniform bounded-denominator conclusions
at infinity under the respective Euler-pattern conditions. -/
theorem roots_with_bounded_coefficients {N ℓ r : ℕ} [Fact ℓ.Prime] (hn : 0 < N) (hr : 0 < r)
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F))
        (b : ℤ) (c : ℚ), c ≠ 0 ∧
      (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0 →
        ∀ P₀ : ℤ[X], P₀ ≠ 0 → ∃ P : ℤ[X], P ≠ 0 ∧ P₀ ∣ P ∧ BoundedGerm R.germ ℓ ((R.width:ℤ)*b) (c:ℂ)
          (expand R.width R.width_pos.ne' (map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)))) ∧
      ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0) →
        ∀ P₀ : ℤ[X], P₀ ≠ 0 → ∃ P : ℤ[X], P ≠ 0 ∧ P₀ ∣ P ∧
          let S := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
          BoundedGerm T.germ ℓ 0 (RationalTranslation.phase r ^ b)
            (expand T.width T.width_pos.ne' (S * rescale (RationalTranslation.phase r) S))) := by
  obtain ⟨G,hG⟩ := exists_rational_expansion x.val nx
  let pos := (Fact.out : ℓ.Prime).pos
  obtain ⟨F,mer,atPoint,R,T,A,B,b,c,U,Uinfo⟩ := roots_and_rational_cusp hn x nx G hG ℓ r pos divisor
  obtain ⟨nz,hu,u₀,series,repr,cusp⟩ := Uinfo
  let f := evaluateOnGammaZero hn A / evaluateOnGammaZero hn B
  have plain : (fun z : ℍ ↦ F z) = f := funext repr
  have trans : (fun z : ℍ ↦ LargePrime.quotientOfTranslate r F z) = RationalTranslation.translate r f / f := by
    ext z
    have h : (((r:ℝ)⁻¹ +ᵥ z:ℍ):ℂ) = (z:ℂ)+(r:ℂ)⁻¹ := by simp [coe_vadd,add_comm]
    change F ((z:ℂ)+(r:ℂ)⁻¹) / F z = f ((r:ℝ)⁻¹ +ᵥ z) / f z
    rw [← h,repr,repr]; rfl
  obtain ⟨modR,modT⟩ := ComplexFourier.plane_radicands_modular hn hr A B
  obtain ⟨z,rp,tp⟩ := regular_points hn hr repr nz hu u₀ cusp
  obtain ⟨R'⟩ := root_with_width pos R (plain ▸ modR) ⟨z,rp⟩
  obtain ⟨T'⟩ := root_with_width pos T (trans ▸ modT) ⟨z,tp⟩
  exact ⟨F,mer,atPoint,R',T',b,c,nz,
    fun pat P₀ p₀ ↦ bounded_plane_root hn x nx divisor hG pat P₀ p₀ nz hu u₀ series repr cusp
      R'.normal R'.power R'.width_pos R'.meromorphic_germ R'.at_infinity,
    fun sup P₀ p₀ ↦ bounded_plane_quotient hn x nx divisor hG hr sup P₀ p₀ nz hu u₀ series repr cusp
      T'.normal T'.power T'.width_pos T'.meromorphic_germ T'.at_infinity⟩

end OggCES.J0.PadicDisc
