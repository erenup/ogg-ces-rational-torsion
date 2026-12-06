module

public import OggCES.ComplexFourierGerms

/-! Roots on the actual upper half-plane from the principal divisor in
the rational affine normalization, including points with ramification. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.ComplexFourier

open Function Filter UpperHalfPlane Polynomial WithZero IsDedekindDomain
open FourierBaseChange GlobalTate
open scoped Polynomial RatFunc Topology Manifold
attribute [local instance] FourierBaseChange.planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg
  GlobalTate.scalarTower GlobalTate.finiteField GlobalTate.separable

variable {N : ℕ} (hn : 0 < N)

def rationalRealization (z : ℍ) : field ℚ N hn.ne' →+* DiscCenter.germs (z:ℂ) :=
  (realization hn z).comp (FourierGalois.rationalInclusion ℂ N hn.ne')

theorem rationalRealization_X (z : ℍ) :
    (rationalRealization hn z (rationalBase ℚ N hn.ne' RatFunc.X)).val =
      ((analyticJ ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
  let a := polynomial hn (C X)
  have jQ : (rationalBase ℚ N hn.ne' RatFunc.X).val = j ℚ := by
    simpa [polynomialBase] using polynomialBase_X ℚ N hn.ne'
  have e : FourierGalois.rationalInclusion ℂ N hn.ne' (rationalBase ℚ N hn.ne' RatFunc.X) =
      algebraMap (plane ℂ N hn.ne') (field ℂ N hn.ne') a := by
    apply Subtype.ext
    change coefficients ℂ (rationalBase ℚ N hn.ne' RatFunc.X).val = a.val
    rw [jQ,show j ℚ = JFourier.asLaurent ℚ IntegralFourier.j from rfl,coefficients_asLaurent]
    simp [a,polynomial_val,LaurentDescent.eval₂vars]
  change (realization hn z _).val = _
  rw [e,realization_regular]
  change ((planeFunction hn a ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (z:ℂ)) ℂ) = _
  rw [show planeFunction hn a = analyticJ by
    rw [show a = polynomial hn (C X) from rfl,planeFunction_polynomial]
    funext w
    simp [evaluate]]

/-- A global meromorphic function representing the specified rational Fourier
element at every upper-half-plane point. The function is a quotient of two
holomorphic plane coordinate polynomials. -/
theorem exists_representative (x : field ℚ N hn.ne') :
    ∃ F : ℂ → ℂ, ∃ hF : MeromorphicOn F {z | 0 < z.im}, ∀ z : ℍ,
      rationalRealization hn z x = DiscCenter.germOf (z:ℂ) F (hF _ z.im_pos) := by
  let := plane_fractionField ℂ N hn.ne'
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (plane ℂ N hn.ne')
    (FourierGalois.rationalInclusion ℂ N hn.ne' x)
  let A := planeFunction hn a ∘ ofComplex
  let B := planeFunction hn b ∘ ofComplex
  have mer (z : ℍ) : MeromorphicAt (A / B) (z:ℂ) :=
    (planeAnalytic hn z a).meromorphicAt.div (planeAnalytic hn z b).meromorphicAt
  refine ⟨A/B,fun z hz ↦ mer ⟨z,hz⟩,fun z ↦ ?_⟩
  change realization hn z (FourierGalois.rationalInclusion ℂ N hn.ne' x) = _
  rw [← e,map_div₀,realization_regular,realization_regular]
  have ng := (map_ne_zero_iff _ (planeGerm_injective hn z)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  apply (div_eq_iff ng).mpr
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have ev : ∀ᶠ w in 𝓝[≠] (z:ℂ), B w ≠ 0 := by
    apply (planeAnalytic hn z b).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro zero
    exact ng (Subtype.ext (Germ.coe_eq.mpr zero))
  filter_upwards [ev] with w nw
  exact (div_mul_cancel₀ (A w) nw).symm

theorem order_of_representative (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (F : ℂ → ℂ) (mer : MeromorphicOn F {z | 0 < z.im})
    (repr : ∀ z : ℍ, rationalRealization hn z (FourierDivisor.function hn.ne' x) =
      DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos))
    (n : ℕ) (div : FourierDivisor.OrdersDivisible hn.ne' x n) (z : ℍ) :
    meromorphicOrderAt F (z:ℂ) ≠ ⊤ ∧ (n:ℤ) ∣ (meromorphicOrderAt F (z:ℂ)).untop₀ := by
  let K := field ℚ N hn.ne'
  let ρ := rationalRealization hn z
  let t := FourierDivisor.function hn.ne' x
  let w := (DiscCenter.germValuation (z:ℂ)).comap ρ
  have hol : AnalyticAt ℂ (analyticJ ∘ ofComplex) (z:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have bounded := DiscCenter.normalization_bounded_of_analytic_coordinate K _ hol ρ (rationalRealization_X hn z)
  have ord := DiscCenter.dvd_order_of_affine_divisor w bounded t n div
  have nt : t ≠ 0 := fun h ↦ nx ((JFourier.asLaurent ℚ).injective
    ((congrArg Subtype.val h).trans (map_zero (JFourier.asLaurent ℚ)).symm))
  have nonzero := (map_ne_zero w).mpr nt
  have eqn : w t = DiscCenter.expNegOrder (meromorphicOrderAt F (z:ℂ)) := by
    change DiscCenter.germValuation (z:ℂ) (rationalRealization hn z t) = _
    rw [repr,DiscCenter.germValuation_apply]
  rw [eqn] at nonzero ord
  cases h : meromorphicOrderAt F (z:ℂ) with
  | top => simp [h] at nonzero
  | coe i => exact ⟨WithTop.coe_ne_top,by simpa [h] using ord⟩

/-- Both analytic roots for any representative with the specified actual germs. -/
theorem roots_of_representative (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (F : ℂ → ℂ)
    (mer : MeromorphicOn F {z | 0 < z.im}) (repr : ∀ z : ℍ,
      rationalRealization hn z (FourierDivisor.function hn.ne' x) = DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos))
    (n r : ℕ) (pos : 0 < n) (div : FourierDivisor.OrdersDivisible hn.ne' x n) :
    LargePrime.AnalyticRoot n F ∧ LargePrime.AnalyticRoot n (LargePrime.quotientOfTranslate r F) := by
  have ord := order_of_representative hn x nx F mer repr n div
  refine ⟨exists_meromorphic_root_upperHalfPlane mer (fun w hw ↦ (ord ⟨w,hw⟩).1) pos
    (fun w hw ↦ (ord ⟨w,hw⟩).2),?_⟩
  let t := (r:ℂ)⁻¹
  have posi (w : ℂ) (hw : 0 < w.im) : 0 < (w+t).im := by simpa [t,Complex.add_im,Complex.inv_im] using hw
  have shifted (w : ℂ) (hw : 0 < w.im) : MeromorphicAt (fun u ↦ F (u+t)) w :=
    (mer (w+t) (posi w hw)).comp_analyticAt (g := fun u : ℂ ↦ u+t) (analyticAt_id.add analyticAt_const)
  have eqn (w : ℂ) (hw : 0 < w.im) :
      meromorphicOrderAt (LargePrime.quotientOfTranslate r F) w =
        ((meromorphicOrderAt F (w+t)).untop₀ - (meromorphicOrderAt F w).untop₀ : ℤ) := by
    change meromorphicOrderAt ((fun u ↦ F (u+t)) / F) w = _
    rw [meromorphicOrderAt_div (shifted w hw) (mer w hw),
      meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
      ← WithTop.coe_untop₀_of_ne_top (ord ⟨w,hw⟩).1,← WithTop.coe_untop₀_of_ne_top (ord ⟨w+t,posi w hw⟩).1]
    norm_cast
  apply exists_meromorphic_root_upperHalfPlane (f := LargePrime.quotientOfTranslate r F) (fun w hw ↦ (shifted w hw).div (mer w hw)) _ pos
  · intro w hw
    rw [eqn w hw,WithTop.untop₀_coe]
    exact dvd_sub (ord ⟨w+t,posi w hw⟩).2 (ord ⟨w,hw⟩).2
  · intro w hw
    rw [eqn w hw]
    exact WithTop.coe_ne_top

/-- A single actual meromorphic representative and both global analytic
roots, without an abstract curve presentation or any local order assumptions. -/
theorem roots_of_rational_divisor (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (n r : ℕ) (pos : 0 < n) (div : FourierDivisor.OrdersDivisible hn.ne' x n) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      LargePrime.AnalyticRoot n F ∧ LargePrime.AnalyticRoot n (LargePrime.quotientOfTranslate r F) := by
  obtain ⟨F,mer,repr⟩ := exists_representative hn (FourierDivisor.function hn.ne' x)
  exact ⟨F,mer,repr,roots_of_representative hn x nx F mer repr n r pos div⟩

end OggCES.J0.ComplexFourier
