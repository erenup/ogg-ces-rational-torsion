import OggCES.GammaOneIntegralFourier
import OggCES.RationalBranchExpansion

/-! # Local realizations of the normalized rational X₁ expansion -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve OggCES.J0 OggCES.J1.Fourier PadicDisc PowerSeries

/-- The p-adic Fourier fraction of an actual rational X₁ function. -/
def localFourierUnit (N p : ℕ) [Fact p.Prime] (f : (x1FunctionField N)ˣ) : (Weierstrass.Frac p)ˣ :=
  Units.map ((IntegralFourier.specialize ℤ_[p]).comp (Fourier.fraction N)).toMonoidHom f

/-- The normalized rational expansion represents the actual p-adic fraction in every
characteristic-zero coefficient field containing a copy of the p-adic integers. -/
theorem normalized_at_prime (N p : ℕ) [Fact p.Prime] (f : (x1FunctionField N)ˣ)
    {G : PowerSeries ℚ} (hG : RationalExpansion (Fourier.fraction N f.val) G)
    {K : Type*} [Field K] [CharZero K] (i : ℤ_[p] →+* K) (inj : Function.Injective i) :
    NormalizedExpansion (localFourierUnit N p f) i (map (Rat.castHom K) G) := by
  obtain ⟨cc, a, b, nb, fraction, u, v, c, nc, expan⟩ := hG
  let z := localFourierUnit N p f
  let t := Int.castRingHom ℤ_[p]
  let A := map t a
  let B := map t b
  have nB : B ≠ 0 := (map_ne_zero_iff _ (PowerSeries.map_injective t Int.cast_injective)).mpr nb
  let m := algebraMap (Weierstrass.Series p) (Weierstrass.Frac p)
  have im := IsFractionRing.injective (Weierstrass.Series p) (Weierstrass.Frac p)
  have first : m A / m B = z.val := by
    change algebraMap _ (Weierstrass.Frac p) (map (Int.castRingHom ℤ_[p]) a) /
      algebraMap _ (Weierstrass.Frac p) (map (Int.castRingHom ℤ_[p]) b) =
        IntegralFourier.specialize ℤ_[p] (Fourier.fraction N f.val)
    simpa only [map_div₀, IntegralFourier.specialize_series] using
      congrArg (IntegralFourier.specialize ℤ_[p]) fraction
  have second : m (Weierstrass.num z) / m (Weierstrass.den z) = z.val :=
    (IsFractionRing.div_surjective (Weierstrass.Series p) z.val).choose_spec.choose_spec.2
  have cross : Weierstrass.num z * B = A * Weierstrass.den z := im (by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff m im).mpr (Weierstrass.den_ne z))
      ((map_ne_zero_iff m im).mpr nB)).mp (second.trans first.symm))
  have mapped := congrArg (map i) cross
  simp only [map_mul] at mapped
  have compat (S : PowerSeries ℤ) :
      map (Rat.castHom K) (map (Int.castRingHom ℚ) S) = map i (map t S) := by ext; simp [t]
  have eqn : map i A * X^u = map i B * X^v * C (c : K) * map (Rat.castHom K) G := by
    simpa only [map_mul, map_pow, map_X, map_C, compat, Rat.coe_castHom] using
      congrArg (map (Rat.castHom K)) expan
  refine ⟨show Rat.castHom K (constantCoeff G) = 1 by rw [cc, map_one],
    u, v, (c : K), Rat.cast_ne_zero.mpr nc, ?_⟩
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (PowerSeries.map_injective i inj)).mpr nB)
  calc
    _ = (map i (Weierstrass.num z) * map i B) * X^u := by ring
    _ = map i (Weierstrass.den z) * (map i A * X^u) := by rw [mapped]; ring
    _ = _ := by rw [eqn]; ring

end OggCES.J1.Cuspidal
