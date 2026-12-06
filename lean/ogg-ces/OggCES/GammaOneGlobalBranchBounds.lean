import OggCES.GammaOneBadPlaceRootBounds
import OggCES.GlobalBranchBounds

/-! # Global denominator bounds for formal radicals of actual X₁ functions -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve OggCES.J0 PadicDisc RootDenominators PowerSeries
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField Polynomial

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {K : Type*} [Field K] [NumberField K]

omit [Fact ℓ.Prime] in
private theorem global_bound (hn : 0 < ℓ) (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    (A : ℤ[X]) (an : A ≠ 0) (S : PowerSeries K)
    (good : ∃ bad : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ bad, IntegralAt w S)
    (F : ℤ[X] → PowerSeries (𝓞 K))
    (bound : ∀ (w : HeightOneSpectrum (𝓞 K)) P, ClearingAt (localFourierUnit N (residuePrime w) f) ℓ P →
      ∃ m : ℕ, 0 < m ∧ IntegralAt w (m • (map (algebraMap _ K) (F P) * S))) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F P) * S) := by
  classical
  apply common_bound_of_finite_places A S good F
  intro bad
  let p (i : bad) := (residuePrime i.val).val
  let (i : bad) : Fact (p i).Prime := ⟨(residuePrime i.val).property⟩
  obtain ⟨P,hP,dvd,clears⟩ := clearing_at_bad_primes N f hn orders p A an
  exact ⟨P,hP,dvd,fun w hw ↦ bound w P (clears ⟨w,hw⟩).some⟩

private theorem int_series_map {D L : Type*} [CommRing D] [CommRing L] (i : D →+* L) (I : PowerSeries ℤ) :
    map i (map (Int.castRingHom D) I) = map (Int.castRingHom L) I := by ext; simp

private theorem rat_series_map {D L : Type*} [Field D] [CharZero D] [Field L] [CharZero L]
    (i : D →+* L) (G : PowerSeries ℚ) : map i (map (Rat.castHom D) G) = map (Rat.castHom L) G := by ext; simp

/-- One integer clears the coefficients over the whole number field, after multiplying
the ordinary normalized root by the integral clearing form. -/
theorem global_ordinary_root (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    (A : ℤ[X]) (an : A ≠ 0) {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    (zero : Fourier.pattern N ℓ (.ofMul f) = 0)
    (S : PowerSeries K) (s0 : constantCoeff S = 1) (branch : S^ℓ = map (Rat.castHom K) G) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (Int.castRingHom K) (PoleClearing.integralClearingForm P) * S) := by
  let F (P : ℤ[X]) := map (Int.castRingHom (𝓞 K)) (PoleClearing.integralClearingForm P)
  have good := hG.almost_integral_root ((map_ne_zero _).mpr f.ne_zero) (Fact.out : ℓ.Prime).pos S s0 branch
  suffices h : ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F P) * S) by
    simpa only [F,int_series_map] using h
  apply global_bound (Fact.out : ℓ.Prime).pos f orders A an S good F
  intro w P T
  let τ := algebraMap K (w.adicCompletion K)
  let ν := algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)
  let _ : CharZero (w.adicCompletion K) := charZero_of_injective_ringHom (f := τ) τ.injective
  have inj : Function.Injective (ν.comp (placeInteger w)) := Subtype.val_injective.comp (placeInteger_injective w)
  obtain ⟨c,_,W,e⟩ := clear_local_root N (residuePrime w) ℓ f T hG zero (placeInteger w) ν inj (map τ S)
    (show τ (constantCoeff S) = 1 by rw [s0,map_one]) (by rw [← map_pow,branch,rat_series_map])
  apply bounded_of_scalar_times_integral w _ c W
  simpa only [F,map_mul,int_series_map] using e

omit [Fact ℓ.Prime] in
/-- Uniform number-field bound for a translated radical of arbitrary positive degree. -/
theorem global_translated_root_of_factors (hn : 0 < ℓ) (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    (A : ℤ[X]) (an : A ≠ 0) {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    {r : ℕ} (hr : r ≠ 0) (factors : TranslationFactors N ℓ r hr f)
    (ζ : 𝓞 K) (phase : ζ^r = 1) (S : PowerSeries K) (s0 : constantCoeff S = 1)
    (branch : S^ℓ * map (Rat.castHom K) G = rescale (ζ:K) (map (Rat.castHom K) G)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      let F := map (Int.castRingHom (𝓞 K)) (PoleClearing.integralClearingForm P)
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F * rescale ζ F) * S) := by
  let F (P : ℤ[X]) := map (Int.castRingHom (𝓞 K)) (PoleClearing.integralClearingForm P)
  have good := hG.almost_integral_translation ((map_ne_zero _).mpr f.ne_zero) hn ζ S s0 branch
  apply global_bound hn f orders A an S good (fun P ↦ F P * rescale ζ (F P))
  intro w P T
  let τ := algebraMap K (w.adicCompletion K)
  let ν := algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)
  let η := algebraMap (𝓞 K) (w.adicCompletionIntegers K)
  let _ : CharZero (w.adicCompletion K) := charZero_of_injective_ringHom (f := τ) τ.injective
  have inj : Function.Injective (ν.comp (placeInteger w)) := Subtype.val_injective.comp (placeInteger_injective w)
  have hz : ν (η ζ) = τ (ζ:K) := rfl
  have loc := congrArg (map τ) branch
  simp only [map_mul,map_pow,← rescale_map,rat_series_map] at loc
  obtain ⟨W,e⟩ := clear_local_translation_of_factors N (residuePrime w) ℓ r hn hr f T hG factors (placeInteger w) ν inj
    (η ζ) (by rw [← map_pow,phase,map_one]) (map τ S) (show τ (constantCoeff S) = 1 by rw [s0,map_one]) (hz ▸ loc)
  refine ⟨1,one_pos,?_⟩
  rw [one_smul]
  refine ⟨W,?_⟩
  have tower (H : PowerSeries (𝓞 K)) : map ν (map η H) = map τ (map (algebraMap _ K) H) := by
    ext; rfl
  have hp : map η (F P * rescale ζ (F P)) =
      let U := map (Int.castRingHom (w.adicCompletionIntegers K)) (PoleClearing.integralClearingForm P)
      U * rescale (η ζ) U := by simp only [map_mul,← rescale_map,F,int_series_map]
  rw [map_mul,← tower,hp]
  exact e

/-- The normalized translated radical has a single denominator over its number
field after multiplying by the clearing form and its phase translate. -/
theorem global_translated_root (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    (A : ℤ[X]) (an : A ≠ 0) {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    {r : ℕ} (hr : r ≠ 0) (supported : ∀ m > 0, ¬ r ∣ m → Fourier.pattern N ℓ (.ofMul f) m = 0)
    (ζ : 𝓞 K) (phase : ζ^r = 1) (S : PowerSeries K) (s0 : constantCoeff S = 1)
    (branch : S^ℓ * map (Rat.castHom K) G = rescale (ζ:K) (map (Rat.castHom K) G)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      let F := map (Int.castRingHom (𝓞 K)) (PoleClearing.integralClearingForm P)
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F * rescale ζ F) * S) := by
  exact global_translated_root_of_factors (Fact.out : ℓ.Prime).pos f orders A an hG hr
    (translationFactors_of_pattern N ℓ r hr f supported) ζ phase S s0 branch

end OggCES.J1.Cuspidal

