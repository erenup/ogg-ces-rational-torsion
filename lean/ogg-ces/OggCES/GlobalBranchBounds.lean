import OggCES.BadPlaceBounds
import OggCES.PlaceCoefficients

/-! Global coefficient bounds for the normalized algebraic root and its
translation after multiplication by holomorphic clearing forms. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries IsDedekindDomain IsDedekindDomain.HeightOneSpectrum RootDenominators
open scoped NumberField Polynomial

variable {N ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K] [NumberField K]

private theorem integer_maps {D L : Type*} [CommRing D] [CommRing L] (j : D →+* L) (F : PowerSeries ℤ) :
    map j (map (Int.castRingHom D) F) = map (Int.castRingHom L) F := by ext; simp

private theorem int_tower (F : PowerSeries ℤ) :
    map (algebraMap (𝓞 K) K) (map (Int.castRingHom (𝓞 K)) F) =
      map (Rat.castHom K) (map (Int.castRingHom ℚ) F) := by ext; simp

private theorem place_tower (v : HeightOneSpectrum (𝓞 K)) (F : PowerSeries (𝓞 K)) :
    map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) (map (algebraMap (𝓞 K) _) F) =
      map (algebraMap K (v.adicCompletion K)) (map (algebraMap (𝓞 K) K) F) := by
  ext n
  simp only [coeff_map]
  rfl

private theorem local_rat_tower {F L : Type*} [Field F] [CharZero F] [Field L] [CharZero L]
    (j : F →+* L) (G : PowerSeries ℚ) :
    map j (map (Rat.castHom F) G) = map (Rat.castHom L) G := by ext; simp

private theorem good_mul {v : HeightOneSpectrum (𝓞 K)} (F : PowerSeries (𝓞 K))
    {S : PowerSeries K} (h : IntegralAt v S) : IntegralAt v (map (algebraMap _ K) F * S) := by
  obtain ⟨W,wh⟩ := h
  exact ⟨map (algebraMap (𝓞 K) _) F * W, by rw [map_mul,place_tower,wh,map_mul]⟩

private theorem lift_presentation {x : IntegralFourier.K} (nx : x ≠ 0)
    {G : PowerSeries ℚ} (hG : RationalExpansion x G) :
    ∃ A B : PowerSeries (𝓞 K), constantCoeff B ≠ 0 ∧ constantCoeff A = constantCoeff B ∧
      map (Rat.castHom K) G * map (algebraMap (𝓞 K) K) B = map (algebraMap (𝓞 K) K) A := by
  obtain ⟨A,B,b₀,ab,e⟩ := hG.integer_presentation nx
  let j := Int.castRingHom (𝓞 K)
  refine ⟨map j A,map j B,(map_ne_zero_iff j Int.cast_injective).mpr b₀,congrArg j ab,?_⟩
  rw [int_tower,int_tower,← map_mul,e]

private theorem translated_presentation {R : Type*} [CommRing R] (T : R →+* R)
    {A B G S : R} (presentation : G * B = A) (branch : S * G = T G) :
    S * (T B * A) = T A * B := by
  rw [← presentation,map_mul]
  calc _ = (S * G) * T B * B := by ring
       _ = _ := by rw [branch]

/-- Local bounds at all places in a finite exceptional set and integrality elsewhere
give one rational integer clearing every coefficient after multiplication by a single form. -/
theorem common_bound_of_finite_places (A : ℤ[X]) (S : PowerSeries K)
    (good : ∃ bad : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ bad, IntegralAt w S)
    (F : ℤ[X] → PowerSeries (𝓞 K))
    (localBound : ∀ bad : Finset (HeightOneSpectrum (𝓞 K)), ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧
      ∀ w ∈ bad, ∃ a : ℕ, 0 < a ∧ IntegralAt w (a • (map (algebraMap _ K) (F P) * S))) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F P) * S) := by
  obtain ⟨bad,hgood⟩ := good
  obtain ⟨P,pn,ap,places⟩ := localBound bad
  exact ⟨P,pn,ap,bounded_series_of_finite_bad _ bad (fun w hw ↦ good_mul _ (hgood w hw)) places⟩

/-- The normalized root of an integral Fourier fraction is integral at almost all
places of its coefficient field. -/
theorem RationalExpansion.almost_integral_root {x : IntegralFourier.K} (nx : x ≠ 0)
    {G : PowerSeries ℚ} (hG : RationalExpansion x G) {n : ℕ} (hn : 0 < n)
    (S : PowerSeries K) (s₀ : constantCoeff S = 1) (branch : S^n = map (Rat.castHom K) G) :
    ∃ bad : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ bad, IntegralAt w S := by
  obtain ⟨U,V,v₀,uv,pr⟩ := lift_presentation (K := K) nx hG
  exact almost_everywhere_integral_root n hn U V v₀ uv S s₀ (branch.symm ▸ pr)

private theorem rescale_constant {R : Type*} [CommRing R] (ζ : R) (a : PowerSeries R) :
    constantCoeff (rescale ζ a) = constantCoeff a := by
  simp only [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul]

/-- The normalized radical of the Fourier translation quotient is integral away
from finitely many places, for each integral phase in the coefficient field. -/
theorem RationalExpansion.almost_integral_translation {x : IntegralFourier.K} (nx : x ≠ 0)
    {G : PowerSeries ℚ} (hG : RationalExpansion x G) {n : ℕ} (hn : 0 < n)
    (ζ : 𝓞 K) (S : PowerSeries K) (s₀ : constantCoeff S = 1)
    (branch : S^n * map (Rat.castHom K) G = rescale (ζ : K) (map (Rat.castHom K) G)) :
    ∃ bad : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ bad, IntegralAt w S := by
  obtain ⟨U,V,v₀,uv,pr⟩ := lift_presentation (K := K) nx hG
  exact almost_everywhere_integral_root n hn (rescale ζ U * V) (rescale ζ V * U)
    (by rw [map_mul,rescale_constant,uv]; exact mul_ne_zero v₀ v₀)
    (by rw [map_mul,map_mul,rescale_constant,rescale_constant,uv]) S s₀
    (by
      simp only [map_mul,← rescale_map]
      exact translated_presentation (rescale (ζ : K)) pr branch)

private theorem global_bound (hN : N ≠ 0) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hN x ℓ) (A : ℤ[X]) (an : A ≠ 0)
    (S : PowerSeries K) (good : ∃ bad : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ bad, IntegralAt w S)
    (F : ℤ[X] → PowerSeries (𝓞 K))
    (localBound : ∀ (w : HeightOneSpectrum (𝓞 K)) P,
      ClearingAt (fourierUnit (residuePrime w) x nx) ℓ P →
      ∃ a : ℕ, 0 < a ∧ IntegralAt w (a • (map (algebraMap _ K) (F P) * S))) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F P) * S) := by
  classical
  apply common_bound_of_finite_places A S good F
  intro bad
  let prime (i : bad) := (residuePrime i.val).val
  let (i : bad) : Fact (prime i).Prime := ⟨(residuePrime i.val).property⟩
  obtain ⟨P,pn,ap,places⟩ := clearing_at_bad_primes hN (Fact.out : ℓ.Prime).pos x nx divisor prime A an
  exact ⟨P,pn,ap,fun w hw ↦ localBound w P (places ⟨w,hw⟩).some⟩

/-- A single integer clears every Fourier coefficient of the root multiplied
by a single holomorphic clearing form. -/
theorem bounded_single_branch (hN : N ≠ 0) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hN x ℓ) (A : ℤ[X]) (an : A ≠ 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (S : PowerSeries K) (s₀ : constantCoeff S = 1) (branch : S^ℓ = map (Rat.castHom K) G)
    (wild : ∃ H : Weierstrass.Series ℓ, constantCoeff H = 1 ∧ H^ℓ = (Weierstrass.unitPart (fourierUnit ℓ x nx)).val) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (Int.castRingHom K) (PoleClearing.integralClearingForm P) * S) := by
  let hn := (Fact.out : ℓ.Prime)
  have good := hG.almost_integral_root nx hn.pos S s₀ branch
  let F (P : ℤ[X]) := map (Int.castRingHom (𝓞 K)) (PoleClearing.integralClearingForm P)
  suffices h : ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F P) * S) by simpa only [F,integer_maps] using h
  apply global_bound hN x nx divisor A an S good F
  intro w P T
  let τ := algebraMap K (w.adicCompletion K)
  let ν := algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)
  let _ : CharZero (w.adicCompletion K) := charZero_of_injective_ringHom (f := τ) τ.injective
  have inj : Function.Injective (ν.comp (placeInteger w)) :=
    Subtype.val_injective.comp (placeInteger_injective w)
  have wildAt (p : ℕ) [Fact p.Prime] (hp : p = ℓ) : ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧
      H^ℓ = (Weierstrass.unitPart (fourierUnit p x nx)).val := by subst p; exact wild
  obtain ⟨c,_,W,e⟩ := T.single x nx hn G hG (placeInteger w) ν inj (map τ S)
    (show τ (constantCoeff S) = 1 by rw [s₀,map_one])
    (by rw [← map_pow,branch,local_rat_tower]) (wildAt _)
  apply bounded_of_scalar_times_integral w _ c W
  simpa only [F,map_mul,integer_maps] using e

/-- A single integer clears all coefficients of the translated quotient times
the two holomorphic clearing forms, also at places over the radical prime. -/
theorem bounded_translated_branch (hN : N ≠ 0) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hN x ℓ) (A : ℤ[X]) (an : A ≠ 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G) {r : ℕ} (hr : r ≠ 0)
    (ζ : 𝓞 K) (phase : ζ^r = 1) (S : PowerSeries K) (s₀ : constantCoeff S = 1)
    (branch : S^ℓ * map (Rat.castHom K) G = rescale (ζ : K) (map (Rat.castHom K) G))
    (wild : ∃ V H : Weierstrass.Series ℓ, constantCoeff H = 1 ∧
      (Weierstrass.unitPart (fourierUnit ℓ x nx)).val = expand r hr V * H^ℓ) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      let F := map (Int.castRingHom (𝓞 K)) (PoleClearing.integralClearingForm P)
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F * rescale ζ F) * S) := by
  let hn := (Fact.out : ℓ.Prime)
  have good := hG.almost_integral_translation nx hn.pos ζ S s₀ branch
  let F (P : ℤ[X]) := map (Int.castRingHom (𝓞 K)) (PoleClearing.integralClearingForm P)
  apply global_bound hN x nx divisor A an S good (fun P ↦ F P * rescale ζ (F P))
  intro w P T
  let τ := algebraMap K (w.adicCompletion K)
  let ν := algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)
  let η := algebraMap (𝓞 K) (w.adicCompletionIntegers K)
  let _ : CharZero (w.adicCompletion K) := charZero_of_injective_ringHom (f := τ) τ.injective
  have inj : Function.Injective (ν.comp (placeInteger w)) := Subtype.val_injective.comp (placeInteger_injective w)
  have wildAt (p : ℕ) [Fact p.Prime] (hp : p = ℓ) : ∃ V H : Weierstrass.Series p, constantCoeff H = 1 ∧
      (Weierstrass.unitPart (fourierUnit p x nx)).val = expand r hr V * H^ℓ := by subst p; exact wild
  have zeta : ν (η ζ) = τ (ζ : K) := rfl
  have locBranch := congrArg (map τ) branch
  simp only [map_mul,map_pow,← rescale_map,local_rat_tower] at locBranch
  obtain ⟨W,e⟩ := T.translated x nx hn G hG (placeInteger w) ν inj hr (η ζ)
    (by rw [← map_pow,phase,map_one]) (map τ S) (show τ (constantCoeff S) = 1 by rw [s₀,map_one])
    (zeta ▸ locBranch) (wildAt _)
  refine ⟨1,one_pos,?_⟩
  rw [one_smul]
  refine ⟨W,?_⟩
  have hp : map η (F P * rescale ζ (F P)) =
      let U := map (Int.castRingHom (w.adicCompletionIntegers K)) (PoleClearing.integralClearingForm P)
      U * rescale (η ζ) U := by simp only [map_mul,← rescale_map,F,integer_maps]
  rw [map_mul,← place_tower,hp]
  exact e

end OggCES.J0.PadicDisc

