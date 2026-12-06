import OggCES.ComplexFourierRoots
import OggCES.TranslatedClearingForm

/-! Uniform cancellation on the complex upper half-plane. A polynomial in
the rational j-coordinate simultaneously makes f and 1/f integral on the
affine normalization. Its associated clearing form controls both signs of
the order, including at elliptic points. -/

section
noncomputable section

namespace OggCES.J0.ComplexFourier

open WithZero Polynomial UpperHalfPlane Filter Function
open GlobalTate
open scoped Polynomial RatFunc Topology Manifold nonZeroDivisors
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable {N : ℕ} (hn : 0 < N)
local notation "K" => field ℚ N hn.ne'

def integerCoordinate (P : ℤ[X]) : K := polynomialBase ℚ N hn.ne' (P.map (algebraMap ℤ ℚ))

/-- A single integer polynomial makes both f and its reciprocal regular.
Any nonzero polynomial multiple keeps this property. -/
theorem common_regular_multiple (x : K) :
    ∃ A : ℤ[X], A ≠ 0 ∧ ∀ P : ℤ[X], A ∣ P →
      IsIntegral ℚ[X] (integerCoordinate hn P * x) ∧ IsIntegral ℚ[X] (integerCoordinate hn P * x⁻¹) := by
  have one (y : K) : ∃ Q : ℤ[X], Q ≠ 0 ∧ IsIntegral ℚ[X] (integerCoordinate hn Q * y) := by
    have alg := (IsFractionRing.isAlgebraic_iff ℚ[X] (RatFunc ℚ) K).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc ℚ) y)
    obtain ⟨D,nd,hi⟩ := alg.exists_integral_multiple
    let Q := IsLocalization.integerNormalization ℤ⁰ D
    obtain ⟨z,_,eqn⟩ := IsLocalization.integerNormalization_spec ℤ⁰ D
    refine ⟨Q,by exact mt IsFractionRing.integerNormalization_eq_zero_iff.mp nd,?_⟩
    change IsIntegral ℚ[X] (algebraMap ℚ[X] K (Q.map _) * y)
    rw [eqn,Algebra.smul_def,map_mul,mul_assoc]
    exact isIntegral_algebraMap.mul (show IsIntegral ℚ[X] (algebraMap _ K D * y) from hi)
  have larger (y : K) (D P : ℤ[X]) (h : D ∣ P)
      (i : IsIntegral ℚ[X] (integerCoordinate hn D * y)) : IsIntegral ℚ[X] (integerCoordinate hn P * y) := by
    obtain ⟨T,rfl⟩ := h
    change IsIntegral ℚ[X] (algebraMap ℚ[X] K ((D*T).map _) * y)
    rw [Polynomial.map_mul,map_mul,mul_comm (algebraMap ℚ[X] K (D.map _)),mul_assoc]
    exact isIntegral_algebraMap.mul i
  obtain ⟨D,nd,id⟩ := one x
  obtain ⟨T,nt,it⟩ := one x⁻¹
  exact ⟨D*T,mul_ne_zero nd nt,fun P hp ↦ ⟨larger x D P ((dvd_mul_right D T).trans hp) id,
    larger x⁻¹ T P ((dvd_mul_left T D).trans hp) it⟩⟩

def polyValue (P : ℤ[X]) : ℂ → ℂ := fun z ↦ P.eval₂ (Int.castRingHom ℂ) (analyticJ (ofComplex z))

private theorem polyRealization (P : ℤ[X]) (z : ℍ) :
    (rationalRealization hn z (integerCoordinate hn P)).val =
      (polyValue P : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
  let ρ := (rationalRealization hn z).comp (algebraMap (RatFunc ℚ) K)
  have h := DiscCenter.polynomial_germ_of_coordinate ρ (analyticJ ∘ ofComplex)
    (rationalRealization_X hn z) (P.map (algebraMap ℤ ℚ))
  change (ρ (algebraMap ℚ[X] (RatFunc ℚ) (P.map _))).val = _
  rw [h]
  congr 1
  funext v
  simp only [polyValue,Polynomial.aeval_def,Polynomial.eval₂_map,Function.comp_apply]
  congr 1

private theorem clearing_order (P : ℤ[X]) (z : ℍ) :
    meromorphicOrderAt (PoleClearing.clearingForm P ∘ ofComplex) (z:ℂ) =
      meromorphicOrderAt (polyValue P) (z:ℂ) := by
  let D := PoleClearing.denominator ∘ ofComplex
  have e : (PoleClearing.clearingForm P ∘ ofComplex) = D^P.natDegree * polyValue P :=
    funext fun w ↦ PoleClearing.clearingForm_apply P (ofComplex w)
  have hd : AnalyticAt ℂ D (z:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp PoleClearing.denominator.holo').analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have nd : D (z:ℂ) ≠ 0 := by
    simp [D,PoleClearing.denominator_eq,ModularForm.discriminant_ne_zero]
  have hc : AnalyticAt ℂ (polyValue P) (z:ℂ) := by
    have j := (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    have h := ((P.map (Int.castRingHom ℂ)).differentiable.analyticAt _).comp j
    have equal : polyValue P =
        (fun t ↦ (P.map (Int.castRingHom ℂ)).eval (analyticJ (ofComplex t))) :=
      funext fun _ ↦ (Polynomial.eval_map ..).symm
    rw [equal]
    exact h
  rw [e,meromorphicOrderAt_mul (hd.pow _).meromorphicAt hc.meromorphicAt,
    (hd.pow _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (pow_ne_zero _ nd),zero_add]

/-- A two-sided bound on the order of the actual representative by the order
of the same holomorphic clearing form, for every point and every multiple. -/
theorem complex_orders_bounded (x : K) (nx : x ≠ 0) (F : ℂ → ℂ) (mer : MeromorphicOn F {z | 0 < z.im})
    (repr : ∀ z : ℍ, rationalRealization hn z x = DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) :
    ∃ A : ℤ[X], A ≠ 0 ∧ ∀ P : ℤ[X], P ≠ 0 → A ∣ P → ∀ z : ℍ,
      ∃ d e : ℤ, meromorphicOrderAt (PoleClearing.clearingForm P ∘ ofComplex) (z:ℂ) = d ∧
        meromorphicOrderAt F (z:ℂ) = e ∧ -d ≤ e ∧ e ≤ d := by
  obtain ⟨A,hA,reg⟩ := common_regular_multiple hn x
  refine ⟨A,hA,fun P np hp z ↦ ?_⟩
  let w := (DiscCenter.germValuation (z:ℂ)).comap (rationalRealization hn z)
  let t := integerCoordinate hn P
  have hol := (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have bounded := DiscCenter.normalization_bounded_of_analytic_coordinate K _ hol (rationalRealization hn z) (rationalRealization_X hn z)
  have val_bound (y : K) (hy : IsIntegral ℚ[X] y) : w y ≤ 1 := bounded ⟨y,hy⟩
  have h1 := val_bound _ (reg P hp).1
  have h2 := val_bound _ (reg P hp).2
  have nt : t ≠ 0 := by
    have n : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr np
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr n
      |> (map_ne_zero (rationalBase ℚ N hn.ne')).mpr
  have pval : w t = DiscCenter.expNegOrder (meromorphicOrderAt (polyValue P) (z:ℂ)) := by
    change DiscCenter.expNegOrder (DiscCenter.germOrder _ (rationalRealization hn z (integerCoordinate hn P)).val) = _
    rw [polyRealization]
    rfl
  have fval : w x = DiscCenter.expNegOrder (meromorphicOrderAt F (z:ℂ)) := by
    change DiscCenter.germValuation _ (rationalRealization hn z x) = _
    rw [repr,DiscCenter.germValuation_apply]
  have n1 := (map_ne_zero w).mpr nt
  have n2 := (map_ne_zero w).mpr nx
  have nf : meromorphicOrderAt F (z:ℂ) ≠ ⊤ := fun h ↦ n2 (by rw [fval,h]; rfl)
  have npv : meromorphicOrderAt (polyValue P) (z:ℂ) ≠ ⊤ := fun h ↦ n1 (by rw [pval,h]; rfl)
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp npv
  obtain ⟨e,he⟩ := WithTop.ne_top_iff_exists.mp nf
  change w (t*x) ≤ 1 at h1
  change w (t*x⁻¹) ≤ 1 at h2
  rw [map_mul,pval,fval,← hd,← he,DiscCenter.expNegOrder_coe,DiscCenter.expNegOrder_coe,← exp_add,← exp_zero,exp_le_exp] at h1
  rw [map_mul,map_inv₀,pval,fval,← hd,← he,DiscCenter.expNegOrder_coe,DiscCenter.expNegOrder_coe,← exp_neg,← exp_add,← exp_zero,exp_le_exp] at h2
  exact ⟨d,e,(clearing_order P z).trans hd.symm,he.symm,by omega,by omega⟩

theorem extension_of_order {Y : ℂ → ℂ} (hm : MeromorphicOn Y {z | 0 < z.im})
    (order : ∀ z : ℍ, 0 ≤ meromorphicOrderAt Y (z:ℂ)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] Y := by
  refine ⟨toMeromorphicNFOn Y _,fun z hz ↦ ?_,fun z ↦ hm.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos⟩
  apply ((meromorphicNFOn_toMeromorphicNFOn Y _) hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [meromorphicOrderAt_toMeromorphicNFOn hm hz]
  exact order ⟨z,hz⟩

theorem root_order_bound {n : ℕ} (hn : 0 < n) {D R F : ℂ → ℂ} {z : ℂ}
    (hd : MeromorphicAt D z) (hr : MeromorphicAt R z) (root : R^n =ᶠ[𝓝[≠] z] F)
    {d e : ℤ} (do' : meromorphicOrderAt D z = d) (fo : meromorphicOrderAt F z = e)
    (hp : 0 ≤ d) (he : -d ≤ e) : 0 ≤ meromorphicOrderAt (D*R) z := by
  have eqn := (meromorphicOrderAt_congr root).trans fo
  rw [meromorphicOrderAt_pow hr] at eqn
  rw [meromorphicOrderAt_mul hd hr,do']
  cases ho : meromorphicOrderAt R z with
  | top => simp
  | coe a =>
    rw [ho] at eqn
    have h : (n:ℤ)*a = e := by exact_mod_cast eqn
    norm_cast
    by_contra! neg
    have na : a ≤ 0 := by omega
    have one : (1:ℤ) ≤ n := by exact_mod_cast hn
    have := mul_le_mul_of_nonpos_right one na
    linarith

/-- A two-sided bound for the radicand cancels interior poles of both analytic
roots, also after translating the clearing form. -/
theorem holomorphic_root_clearings_of_orders (F : ℂ → ℂ)
    (mer : MeromorphicOn F {z | 0 < z.im})
    (A : ℤ[X])
    (bounds : ∀ P : ℤ[X], P ≠ 0 → A ∣ P → ∀ z : ℍ,
      ∃ d e : ℤ, meromorphicOrderAt (PoleClearing.clearingForm P ∘ ofComplex) (z:ℂ) = d ∧
        meromorphicOrderAt F (z:ℂ) = e ∧ -d ≤ e ∧ e ≤ d)
    {n r : ℕ} (pos : 0 < n) (R W : ℂ → ℂ)
    (mr : MeromorphicOn R {z | 0 < z.im}) (mw : MeromorphicOn W {z | 0 < z.im})
    (root : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z:ℂ)] F)
    (translated : ∀ z : ℍ, W^n =ᶠ[𝓝[≠] (z:ℂ)] LargePrime.quotientOfTranslate r F) :
    ∀ P : ℤ[X], P ≠ 0 → A ∣ P →
      let D := PoleClearing.clearingForm P ∘ ofComplex
      let T := fun v : ℂ ↦ D (v+(r:ℂ)⁻¹)
      (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] D*R) ∧
      (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (D*T)*W) := by
  intro P np dv
  let D := PoleClearing.clearingForm P ∘ ofComplex
  let t := (r:ℂ)⁻¹
  let T := fun v : ℂ ↦ D (v+t)
  have interior (z : ℍ) : 0 < ((z:ℂ)+t).im := by simpa [t,Complex.add_im,Complex.inv_im] using z.im_pos
  have hd (z : ℍ) : MeromorphicAt D (z:ℂ) := ((UpperHalfPlane.mdifferentiable_iff.mp
    (PoleClearing.clearingForm P).holo').analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt
  have shift (z : ℍ) {G : ℂ → ℂ} (h : MeromorphicAt G ((z:ℂ)+t)) :
      MeromorphicAt (fun v ↦ G (v+t)) (z:ℂ) := h.comp_analyticAt (g := fun v : ℂ ↦ v+t) (analyticAt_id.add analyticAt_const)
  have ht (z : ℍ) : MeromorphicAt T (z:ℂ) := shift z (hd ⟨_,interior z⟩)
  refine ⟨extension_of_order (fun z hz ↦ (hd ⟨z,hz⟩).mul (mr z hz)) (fun z ↦ ?_),
    extension_of_order (fun z hz ↦ ((hd ⟨z,hz⟩).mul (ht ⟨z,hz⟩)).mul (mw z hz)) (fun z ↦ ?_)⟩
  · obtain ⟨d,e,cd,cf,lo,hi⟩ := bounds P np dv z
    exact root_order_bound pos (hd z) (mr _ z.im_pos) (root z) cd cf (by omega) lo
  · obtain ⟨d,e,cd,cf,lo,hi⟩ := bounds P np dv z
    obtain ⟨d',e',cd',cf',lo',hi'⟩ := bounds P np dv ⟨_,interior z⟩
    have od : meromorphicOrderAt (D*T) (z:ℂ) = ((d+d' : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_mul (hd z) (ht z)]
      change meromorphicOrderAt D (z:ℂ) + meromorphicOrderAt (fun v ↦ D (v+t)) (z:ℂ) = _
      rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,cd,cd']
      norm_cast
    have of' : meromorphicOrderAt (LargePrime.quotientOfTranslate r F) (z:ℂ) = ((e'-e : ℤ) : WithTop ℤ) := by
      change meromorphicOrderAt ((fun v ↦ F (v+t)) / F) (z:ℂ) = _
      rw [meromorphicOrderAt_div (shift z (mer _ (interior z))) (mer _ z.im_pos),
        meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,cf,cf']
      norm_cast
    exact root_order_bound pos ((hd z).mul (ht z)) (mw _ z.im_pos) (translated z) od of' (by omega) (by omega)

/-- The same polynomial and all its nonzero multiples clear the interior
poles of either chosen radical. The translated case uses both clearing
factors, evaluated at z and z+1/r. -/
theorem holomorphic_root_clearings (x : K) (nx : x ≠ 0) (F : ℂ → ℂ)
    (mer : MeromorphicOn F {z | 0 < z.im})
    (repr : ∀ z : ℍ, rationalRealization hn z x = DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos))
    {n r : ℕ} (pos : 0 < n) (R W : ℂ → ℂ)
    (mr : MeromorphicOn R {z | 0 < z.im}) (mw : MeromorphicOn W {z | 0 < z.im})
    (root : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z:ℂ)] F)
    (translated : ∀ z : ℍ, W^n =ᶠ[𝓝[≠] (z:ℂ)] LargePrime.quotientOfTranslate r F) :
    ∃ A : ℤ[X], A ≠ 0 ∧ ∀ P : ℤ[X], P ≠ 0 → A ∣ P →
      let D := PoleClearing.clearingForm P ∘ ofComplex
      let T := fun v : ℂ ↦ D (v+(r:ℂ)⁻¹)
      (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] D*R) ∧
      (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (D*T)*W) := by
  obtain ⟨A,na,bounds⟩ := complex_orders_bounded hn x nx F mer repr
  exact ⟨A,na,holomorphic_root_clearings_of_orders F mer A bounds pos R W mr mw root translated⟩

end OggCES.J0.ComplexFourier

