module

public import OggCES.WeierstrassBranchBounds

/-! Normalized expansions over ℚ and compatibility with every finite-place
realization of the same integral Fourier fraction. -/
@[expose] public section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries

/-- A rational unit expansion, with numerator and denominator in the original
integer Fourier series ring and arbitrary Laurent order. -/
def RationalExpansion (x : IntegralFourier.K) (G : PowerSeries ℚ) : Prop :=
  constantCoeff G = 1 ∧ ∃ a b : PowerSeries ℤ, b ≠ 0 ∧
    algebraMap _ IntegralFourier.K a / algebraMap _ IntegralFourier.K b = x ∧
    ∃ (u v : ℕ) (c : ℚ), c ≠ 0 ∧ map (Int.castRingHom ℚ) a * X^u =
      map (Int.castRingHom ℚ) b * X^v * C c * G

private theorem normalized_decomposition {F : Type*} [Field F] (a : PowerSeries F) (ha : a ≠ 0) :
    ∃ (u : ℕ) (c : F) (U : (PowerSeries F)ˣ), c ≠ 0 ∧ constantCoeff U.val = 1 ∧ a = X^u * C c * U.val := by
  let t := a.divXPowOrder
  let c := constantCoeff t
  have hc : c ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr ha
  let v := C c⁻¹ * t
  have h0 : constantCoeff v = 1 := by simp [v,c,hc,t]
  have unit := isUnit_iff_constantCoeff.mpr (h0 ▸ isUnit_one)
  refine ⟨a.order.toNat,c,unit.unit,hc,by rwa [unit.unit_spec],?_⟩
  rw [unit.unit_spec,show v = C c⁻¹ * t from rfl,mul_assoc,← mul_assoc (C c),← map_mul,
    mul_inv_cancel₀ hc,map_one,one_mul]
  exact X_pow_order_mul_divXPowOrder.symm

theorem exists_rational_expansion (x : IntegralFourier.K) (nx : x ≠ 0) :
    ∃ G : PowerSeries ℚ, RationalExpansion x G := by
  obtain ⟨a,b,hb,eqn⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) x
  have ha : a ≠ 0 := by rintro rfl; exact nx (by simpa using eqn.symm)
  have b0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  let i := map (Int.castRingHom ℚ)
  have inj := PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  obtain ⟨u,c,U,nc,cU,eU⟩ := normalized_decomposition (i a) ((map_ne_zero_iff i inj).mpr ha)
  obtain ⟨v,d,V,nd,cV,eV⟩ := normalized_decomposition (i b) ((map_ne_zero_iff i inj).mpr b0)
  let G := U / V
  have gV : G.val * V.val = U.val := congrArg Units.val (div_mul_cancel U V)
  have g1 : constantCoeff G.val = 1 := by
    have h := congrArg constantCoeff gV
    simpa only [map_mul,cU,cV,mul_one] using h
  refine ⟨G.val,g1,a,b,b0,eqn,v,u,c/d,div_ne_zero nc nd,?_⟩
  change i a * X^v = i b * X^u * C (c/d) * G.val
  rw [eU,eV]
  have dc : C d * C (c/d) = (C c : PowerSeries ℚ) := by rw [← map_mul,mul_comm d,div_mul_cancel₀ _ nd]
  calc _ = (X^v*X^u) * (C c * U.val) := by ring
       _ = _ := by rw [← dc,← gV]; ring

/-- Descend a Laurent monomial equality to any chosen presentation of the
same nonzero p-adic fraction. -/
private theorem normalized_of_presentation {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (z : (Weierstrass.Frac p)ˣ) (i : ℤ_[p] →+* K) (inj : Function.Injective i)
    (a b : Weierstrass.Series p) (hb : b ≠ 0)
    (ratio : algebraMap _ (Weierstrass.Frac p) a / algebraMap _ (Weierstrass.Frac p) b = z.val)
    (G : PowerSeries K) (cc : constantCoeff G = 1) (u v : ℕ) (c : K) (nc : c ≠ 0)
    (eqn : map i a * X^u = map i b * X^v * C c * G) : NormalizedExpansion z i G := by
  let m := algebraMap (Weierstrass.Series p) (Weierstrass.Frac p)
  have injm := IsFractionRing.injective (Weierstrass.Series p) (Weierstrass.Frac p)
  have self : m (Weierstrass.num z) / m (Weierstrass.den z) = z.val :=
    (IsFractionRing.div_surjective (Weierstrass.Series p) z.val).choose_spec.choose_spec.2
  have crossF := (div_eq_div_iff ((map_ne_zero_iff m injm).mpr (Weierstrass.den_ne z))
    ((map_ne_zero_iff m injm).mpr hb)).mp (self.trans ratio.symm)
  have cross : Weierstrass.num z * b = a * Weierstrass.den z := by
    apply injm
    simpa only [map_mul] using crossF
  have mapped := congrArg (map i) cross
  simp only [map_mul] at mapped
  refine ⟨cc,u,v,c,nc,?_⟩
  apply mul_right_cancel₀ ((map_ne_zero_iff _ (PowerSeries.map_injective i inj)).mpr hb)
  calc _ = (map i (Weierstrass.num z) * map i b) * X^u := by ring
       _ = map i (Weierstrass.den z) * (map i a * X^u) := by rw [mapped]; ring
       _ = _ := by rw [eqn]; ring

/-- The same normalized rational expansion represents the fraction at every
prime, after embedding coefficients in any local characteristic-zero field. -/
theorem RationalExpansion.at_prime {N p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) {G : PowerSeries ℚ} (hG : RationalExpansion x.val G)
    (i : ℤ_[p] →+* K) (inj : Function.Injective i) :
    NormalizedExpansion (fourierUnit p x nx) i (map (Rat.castHom K) G) := by
  obtain ⟨cc,a,b,nb,r,u,v,c,nc,eqn⟩ := hG
  let j := Int.castRingHom ℤ_[p]
  have jb : map j b ≠ 0 := (map_ne_zero_iff _ (PowerSeries.map_injective j Int.cast_injective)).mpr nb
  have ratio := congrArg (IntegralFourier.specialize ℤ_[p]) r
  simp only [map_div₀,IntegralFourier.specialize_series] at ratio
  apply normalized_of_presentation (fourierUnit p x nx) i inj (map j a) (map j b) jb ratio _
    (show Rat.castHom K (constantCoeff G) = 1 by rw [cc,map_one]) u v (c:K) (Rat.cast_ne_zero.mpr nc)
  have compat (f : PowerSeries ℤ) : map (Rat.castHom K) (map (Int.castRingHom ℚ) f) = map i (map j f) := by
    ext n
    simp [j]
  simpa only [map_mul,map_pow,map_X,map_C,compat,Rat.coe_castHom] using congrArg (map (Rat.castHom K)) eqn


private theorem normalized_integer_series (a : PowerSeries ℤ) (ha : a ≠ 0) :
    let j := Int.castRingHom ℚ
    normalizedTaylor (map j a) = C (j (constantCoeff a.divXPowOrder))⁻¹ * map j a.divXPowOrder := by
  let j := Int.castRingHom ℚ
  have hn := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr ha
  have h0 : constantCoeff (map j a.divXPowOrder) = j (constantCoeff a.divXPowOrder) := rfl
  have n0 := (map_ne_zero_iff j Int.cast_injective).mpr hn
  calc normalizedTaylor (map j a) =
      normalizedTaylor (map j (X^a.order.toNat*a.divXPowOrder)) := congrArg _ (congrArg (map j) X_pow_order_mul_divXPowOrder.symm)
       _ = _ := by
         rw [map_mul,map_pow,map_X,map_mul,map_pow,normalizedTaylor_X,one_pow,one_mul,
           normalizedTaylor_unit _ (h0 ▸ n0),h0]

/-- The rational unit expansion always has an integral numerator and
denominator with the same nonzero constant coefficient. -/
theorem RationalExpansion.integer_presentation {x : IntegralFourier.K} (nx : x ≠ 0) {G : PowerSeries ℚ}
    (hG : RationalExpansion x G) :
    ∃ A B : PowerSeries ℤ, constantCoeff B ≠ 0 ∧ constantCoeff A = constantCoeff B ∧
      G * map (Int.castRingHom ℚ) B = map (Int.castRingHom ℚ) A := by
  obtain ⟨g₁,a,b,nb,r,u,v,c,nc,eqn⟩ := hG
  have na : a ≠ 0 := by rintro rfl; exact nx (by simpa using r.symm)
  let a' := a.divXPowOrder
  let b' := b.divXPowOrder
  let α := constantCoeff a'
  let β := constantCoeff b'
  let j := Int.castRingHom ℚ
  have ha : α ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr na
  have hb : β ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr nb
  refine ⟨C β * a',C α * b',?_,?_,?_⟩
  · simpa [α,β] using mul_ne_zero ha hb
  · simp [α,β,mul_comm]
  have h := congrArg normalizedTaylor eqn
  simp only [map_mul,map_pow,normalizedTaylor_X,one_pow,mul_one,normalizedTaylor_C c nc,
    normalizedTaylor_unit G (g₁ ▸ one_ne_zero),g₁,inv_one,map_one,one_mul,
    normalized_integer_series a na,normalized_integer_series b nb] at h
  change C (j α)⁻¹ * map j a' = C (j β)⁻¹ * map j b' * G at h
  have aa : C (j α) * C (j α)⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ ((map_ne_zero_iff j Int.cast_injective).mpr ha),map_one]
  have bb : C (j β) * C (j β)⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ ((map_ne_zero_iff j Int.cast_injective).mpr hb),map_one]
  change G * map j (C α * b') = map j (C β * a')
  simp only [map_mul,map_C]
  calc _ = (C (j α) * C (j β)) * (C (j β)⁻¹ * map j b' * G) := by
             rw [show C (j α) * C (j β) * (C (j β)⁻¹ * map j b' * G) =
               (C (j β) * C (j β)⁻¹) * (G * (C (j α) * map j b')) by ring,bb,one_mul]
       _ = _ := by rw [← h,show C (j α) * C (j β) * (C (j α)⁻¹ * map j a') =
                      (C (j α) * C (j α)⁻¹) * (C (j β) * map j a') by ring,aa,one_mul]

end OggCES.J0.PadicDisc
