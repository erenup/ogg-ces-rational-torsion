import OggCES.GlobalBranchBounds

/-! # Uniform denominator bounds for an ordinary radical of composite degree

The geometric denominator clearing works for every positive exponent. At primes
dividing the exponent we use a root of the normalized unit, and at the other
primes Hensel lifting provides one. -/

noncomputable section
namespace OggCES.J0.PadicDisc.Composite
open PowerSeries IsDedekindDomain IsDedekindDomain.HeightOneSpectrum RootDenominators
open scoped NumberField Polynomial

variable {N n ℓ p : ℕ}

section Local
variable [Fact p.Prime] {R K : Type*} [CommRing R] [Field K] [CharZero K]

private theorem transport_cleared {D : ℤ_[p][X]} {P : ℤ[X]} (j : ℤ_[p] →+* R)
    (h : (D : Weierstrass.Series p) ∣ map (Int.castRingHom ℤ_[p]) (PoleClearing.integralClearingForm P)) :
    map j (D : Weierstrass.Series p) ∣ map (Int.castRingHom R) (PoleClearing.integralClearingForm P) := by
  have eqn (F : PowerSeries ℤ) : map j (map (Int.castRingHom ℤ_[p]) F) = map (Int.castRingHom R) F := by ext; simp
  exact eqn _ ▸ map_dvd (map j) h

/-- A root of the normalized unit gives a bound for the cleared branch at this place. -/
theorem local_branch {P : ℤ[X]} (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (hn : 0 < n)
    (T : ClearingAt (fourierUnit p x nx) n P) (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (j : ℤ_[p] →+* R) (i : R →+* K) (inj : Function.Injective (i.comp j))
    (S : PowerSeries K) (s0 : constantCoeff S = 1) (branch : S^n = map (Rat.castHom K) G)
    (unit : ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧
      H^n = (Weierstrass.unitPart (fourierUnit p x nx)).val) :
    ∃ c : K, c ≠ 0 ∧ ∃ W : PowerSeries R,
      map (Int.castRingHom K) (PoleClearing.integralClearingForm P) * S = C c * map i W := by
  obtain ⟨U,u₀,up⟩ := unit
  have aux := T.toRadicalPair.clear_root hn j i inj _ S (hG.at_prime x nx _ inj) s0 branch
    (map j U) (show j (constantCoeff U) = 1 by rw [u₀,map_one])
    (by rw [← map_pow,up]) _ (transport_cleared j T.denominator_cleared)
  have eqn (F : PowerSeries ℤ) : map i (map (Int.castRingHom R) F) = map (Int.castRingHom K) F := by ext; simp
  simpa only [eqn] using aux

/-- Only residue primes dividing the exponent need a separate unit-root test. -/
theorem all_unit_roots (hn : 0 < n) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (wild : ∀ (q : ℕ) [Fact q.Prime], q ∣ n → ∃ H : Weierstrass.Series q,
      constantCoeff H = 1 ∧ H^n = (Weierstrass.unitPart (fourierUnit q x nx)).val) :
    ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧ H^n = (Weierstrass.unitPart (fourierUnit p x nx)).val := by
  by_cases d : p ∣ n
  · exact wild p d
  · obtain ⟨H, c, pow⟩ := LocalRoot.exists_root_of_isUnit n hn (PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr d)))
      _ (Weierstrass.constant_unitPart (fourierUnit p x nx))
    exact ⟨H.val, c, pow⟩

end Local

variable {K : Type*} [Field K] [NumberField K]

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

private theorem global_bound (positive : 0 < ℓ) (hN : N ≠ 0) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hN x ℓ) (A : ℤ[X]) (an : A ≠ 0)
    (S : PowerSeries K) (good : ∃ bad : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ bad, IntegralAt w S)
    (F : ℤ[X] → PowerSeries (𝓞 K))
    (localBound : ∀ (w : HeightOneSpectrum (𝓞 K)) P,
      ClearingAt (fourierUnit (residuePrime w) x nx) ℓ P →
      ∃ a : ℕ, 0 < a ∧ IntegralAt w (a • (map (algebraMap _ K) (F P) * S))) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F P) * S) := by
  classical
  obtain ⟨bad,hgood⟩ := good
  let prime (i : bad) := (residuePrime i.val).val
  let (i : bad) : Fact (prime i).Prime := ⟨(residuePrime i.val).property⟩
  obtain ⟨P,pn,ap,places⟩ := clearing_at_bad_primes hN positive x nx divisor prime A an
  exact ⟨P,pn,ap,bounded_series_of_finite_bad _ bad (fun w hw ↦ good_mul _ (hgood w hw))
    (fun w hw ↦ localBound w P (places ⟨w,hw⟩).some)⟩

/-- One integer clears all coefficients of the normalized branch multiplied
by a holomorphic clearing form, including every residue prime of the exponent. -/
theorem bounded_branch (hn : 0 < ℓ) (hN : N ≠ 0) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hN x ℓ) (A : ℤ[X]) (an : A ≠ 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (S : PowerSeries K) (s₀ : constantCoeff S = 1) (branch : S^ℓ = map (Rat.castHom K) G)
    (units : ∀ (p : ℕ) [Fact p.Prime], ∃ H : Weierstrass.Series p, constantCoeff H = 1 ∧
      H^ℓ = (Weierstrass.unitPart (fourierUnit p x nx)).val) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (Int.castRingHom K) (PoleClearing.integralClearingForm P) * S) := by
  obtain ⟨U,V,v₀,uv,pr⟩ := lift_presentation (K := K) nx hG
  have good := almost_everywhere_integral_root ℓ hn U V v₀ uv S s₀ (branch.symm ▸ pr)
  let F (P : ℤ[X]) := map (Int.castRingHom (𝓞 K)) (PoleClearing.integralClearingForm P)
  suffices h : ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K),
      map (algebraMap _ K) W = M • (map (algebraMap _ K) (F P) * S) by simpa only [F,integer_maps] using h
  apply global_bound hn hN x nx divisor A an S good F
  intro w P T
  let τ := algebraMap K (w.adicCompletion K)
  let ν := algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)
  let _ : CharZero (w.adicCompletion K) := charZero_of_injective_ringHom (f := τ) τ.injective
  have inj : Function.Injective (ν.comp (placeInteger w)) :=
    Subtype.val_injective.comp (placeInteger_injective w)
  obtain ⟨c,_,W,e⟩ := local_branch x nx hn T G hG (placeInteger w) ν inj (map τ S)
    (show τ (constantCoeff S) = 1 by rw [s₀,map_one])
    (by rw [← map_pow,branch,local_rat_tower]) (units _)
  apply bounded_of_scalar_times_integral w _ c W
  simpa only [F,map_mul,integer_maps] using e

end OggCES.J0.PadicDisc.Composite

