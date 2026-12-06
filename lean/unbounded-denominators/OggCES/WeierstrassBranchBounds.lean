module

public import OggCES.LocalDivisorBounds

/-! A common denominator for the actual formal branch of a root and of its
translate over a local coefficient field. All comparisons use the same
normalized expansion of the original Fourier fraction. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries
open scoped Polynomial

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

/-- Remove the power of X and the leading scalar from an ordinary power series. -/
def normalizedTaylor : PowerSeries K →* PowerSeries K where
  toFun f := C (constantCoeff f.divXPowOrder)⁻¹ * f.divXPowOrder
  map_one' := by simp [divXPowOrder_one]
  map_mul' f g := by
    simp only [divXPowOrder_mul,map_mul,mul_inv_rev]
    ring

theorem normalizedTaylor_unit (f : PowerSeries K) (h : constantCoeff f ≠ 0) :
    normalizedTaylor f = C (constantCoeff f)⁻¹ * f := by
  have k : f.order = 0 := by by_contra h'; exact h (order_ne_zero_iff_constCoeff_eq_zero.mp h')
  have h' : f.divXPowOrder = f := by simpa [k] using (X_pow_order_mul_divXPowOrder (f := f))
  simp [normalizedTaylor,h']

@[simp] theorem normalizedTaylor_X : normalizedTaylor (X : PowerSeries K) = 1 := by
  simp [normalizedTaylor,divXPowOrder_X]

theorem normalizedTaylor_C (a : K) (ha : a ≠ 0) : normalizedTaylor (C a) = 1 := by
  rw [normalizedTaylor_unit _ (by simpa),constantCoeff_C,← map_mul,inv_mul_cancel₀ ha,map_one]

theorem map_preparedUnit (i : ℤ_[p] →+* K) (inj : Function.Injective i) (a : Weierstrass.Series p) (na : a ≠ 0) :
    normalizedTaylor (map i a) = normalizedTaylor (map i ((Weierstrass.prepare a na).poly : Weierstrass.Series p)) *
      map i (Weierstrass.preparedUnit a na).val := by
  let W := Weierstrass.prepare a na
  let b : ℤ_[p]ˣ := Units.map constantCoeff.toMonoidHom W.unit
  have wu : W.unit.val = C (b : ℤ_[p]) * (Weierstrass.preparedUnit a na).val := by
    have h : Units.map C.toMonoidHom b * Weierstrass.preparedUnit a na = W.unit := by
      change Units.map C.toMonoidHom b * (W.unit / Units.map C.toMonoidHom b) = _
      rw [mul_comm,div_mul_cancel]
    exact (congrArg Units.val h).symm
  have c1 : constantCoeff (map i (Weierstrass.preparedUnit a na).val) = 1 := by
    change i (constantCoeff (Weierstrass.normalize W.unit).val) = _
    rw [Weierstrass.constant_normalize,map_one]
  change normalizedTaylor (map i a) = normalizedTaylor (map i (W.poly : Weierstrass.Series p)) * _
  conv_lhs => rw [W.equation,wu]
  simp only [map_mul,map_C]
  rw [
    normalizedTaylor_C _ ((map_ne_zero_iff i inj).mpr (pow_ne_zero _ (NeZero.ne _))),
    normalizedTaylor_C _ ((map_ne_zero_iff i inj).mpr b.ne_zero),
    normalizedTaylor_unit (map i (Weierstrass.preparedUnit a na).val) (c1 ▸ one_ne_zero),c1,inv_one,map_one]
  simp

/-- G is the unit series obtained from the expansion of the fraction by
removing its leading coefficient and its integer power of q. -/
def NormalizedExpansion (z : (Weierstrass.Frac p)ˣ) (i : ℤ_[p] →+* K) (G : PowerSeries K) : Prop :=
  constantCoeff G = 1 ∧ ∃ (u v : ℕ) (c : K), c ≠ 0 ∧
    (map i (Weierstrass.num z)) * X^u = (map i (Weierstrass.den z)) * X^v * C c * G

/-- The normalized expansion of the original fraction equals the reduced
polynomial ratio times the canonical normalized unit from Weierstrass preparation. -/
theorem normalized_reduction (z : (Weierstrass.Frac p)ˣ) (i : ℤ_[p] →+* K)
    (inj : Function.Injective i) (G : PowerSeries K) (expan : NormalizedExpansion z i G) :
    let D := fractionReduction z
    G * normalizedTaylor (map i (D.den : Weierstrass.Series p)) =
      normalizedTaylor (map i (D.num : Weierstrass.Series p)) * map i (Weierstrass.unitPart z).val := by
  obtain ⟨g1,u,v,c,nc,h⟩ := expan
  let D := fractionReduction z
  let a := Weierstrass.num z
  let b := Weierstrass.den z
  let A := (Weierstrass.prepare a (Weierstrass.num_ne z)).poly
  let B := (Weierstrass.prepare b (Weierstrass.den_ne z)).poly
  let F (P : Polynomial ℤ_[p]) := normalizedTaylor (map i (P : Weierstrass.Series p))
  have hx := congrArg normalizedTaylor h
  simp only [map_mul,map_pow,normalizedTaylor_X,one_pow,mul_one,normalizedTaylor_C c nc,
    normalizedTaylor_unit G (g1 ▸ one_ne_zero),g1,inv_one,map_one,one_mul] at hx
  rw [map_preparedUnit i inj _ (Weierstrass.num_ne z),map_preparedUnit i inj _ (Weierstrass.den_ne z)] at hx
  let ua := Weierstrass.preparedUnit a (Weierstrass.num_ne z)
  let ub := Weierstrass.preparedUnit b (Weierstrass.den_ne z)
  change F A * map i ua.val = F B * map i ub.val * G at hx
  let m := (normalizedTaylor.comp (map i).toMonoidHom).comp Polynomial.coeToPowerSeries.ringHom.toMonoidHom
  have ex : m Polynomial.X = 1 := by simp [m]
  have cross := congrArg m D.eqn
  simp only [map_mul,map_pow,ex,one_pow,one_mul] at cross
  change F D.num * F B = F A * F D.den at cross
  have un : Weierstrass.unitPart z * ub = ua := by
    have eqn : algebraMap _ (Weierstrass.Frac p) a / algebraMap _ (Weierstrass.Frac p) b = z.val :=
      (IsFractionRing.div_surjective (Weierstrass.Series p) z.val).choose_spec.choose_spec.2
    rw [Weierstrass.unitPart_ratio (Weierstrass.num_ne z) (Weierstrass.den_ne z) _ eqn]
    exact div_mul_cancel _ _
  have un' : map i (Weierstrass.unitPart z).val * map i ub.val = map i ua.val := by
    rw [← map_mul]; exact congrArg (fun t : (Weierstrass.Series p)ˣ ↦ map i t.val) un
  have BN : F B ≠ 0 := by
    have nb : map i (B : Weierstrass.Series p) ≠ 0 := by
      apply (map_ne_zero_iff _ (PowerSeries.map_injective i inj)).mpr
      exact Polynomial.coe_eq_zero_iff.not.mpr
        (Weierstrass.prepare b (Weierstrass.den_ne z)).distinguished.monic.ne_zero
    let s := (map i (B : Weierstrass.Series p)).divXPowOrder
    have n₀ : constantCoeff s ≠ 0 := (constantCoeff_divXPowOrder_eq_zero_iff.not).mpr nb
    have ns : s ≠ 0 := fun eq ↦ n₀ (eq ▸ map_zero _)
    exact mul_ne_zero ((map_ne_zero_iff C C_injective).mpr (inv_ne_zero n₀)) ns
  have uN : map i ub.val ≠ 0 := (ub.isUnit.map (map i)).ne_zero
  change G * F D.den = F D.num * map i (Weierstrass.unitPart z).val
  apply mul_right_cancel₀ (mul_ne_zero BN uN)
  calc
    _ = (F B * map i ub.val * G) * F D.den := by ring
    _ = (F A * F D.den) * map i ua.val := by rw [← hx]; ring
    _ = _ := by rw [← cross,← un']; ring


private theorem polynomial_constant (i : ℤ_[p] →+* K) (D : Polynomial ℤ_[p]) :
    constantCoeff (map i (D : Weierstrass.Series p)) = i (D.coeff 0) := by
  change i (constantCoeff (D : Weierstrass.Series p)) = _
  rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]

/-- Exact scalar and powers for the normalized rational expansion, over
any local coefficient field embedding the p-adic integers. -/
theorem RadicalPair.expansion {z : (Weierstrass.Frac p)ˣ} {n : ℕ}
    (H : RadicalPair (fractionReduction z) n) (i : ℤ_[p] →+* K) (inj : Function.Injective i)
    (G : PowerSeries K) (hG : NormalizedExpansion z i G) :
    let A := map i (H.num : Weierstrass.Series p)
    let B := map i (H.den : Weierstrass.Series p)
    let c := i (H.den.coeff 0) / i (H.num.coeff 0)
    G * B^n = (C c * A)^n * map i (Weierstrass.unitPart z).val := by
  let A := map i (H.num : Weierstrass.Series p)
  let B := map i (H.den : Weierstrass.Series p)
  let a := i (H.num.coeff 0)
  let b := i (H.den.coeff 0)
  have na : a ≠ 0 := (map_ne_zero_iff i inj).mpr H.numZero
  have nb : b ≠ 0 := (map_ne_zero_iff i inj).mpr H.denZero
  have eqn := normalized_reduction z i inj G hG
  dsimp only at eqn
  rw [← H.numPow,← H.denPow,Polynomial.coe_pow,Polynomial.coe_pow,
    map_pow,map_pow,map_pow,map_pow] at eqn
  change G * (normalizedTaylor B)^n = (normalizedTaylor A)^n * _ at eqn
  have ca : constantCoeff A = a := polynomial_constant i H.num
  have cb : constantCoeff B = b := polynomial_constant i H.den
  rw [normalizedTaylor_unit B (cb ▸ nb),normalizedTaylor_unit A (ca ▸ na),ca,cb] at eqn
  have cancel : C b * C b⁻¹ = (1 : PowerSeries K) := by rw [← map_mul,mul_inv_cancel₀ nb,map_one]
  change G * B^n = (C (b/a) * A)^n * _
  calc
    G * B^n = G * ((C b * C b⁻¹) * B)^n := by rw [cancel,one_mul]
    _ = (C b)^n * (G * (C b⁻¹ * B)^n) := by rw [mul_assoc,mul_pow]; ring
    _ = _ := by rw [eqn,div_eq_mul_inv,map_mul,mul_pow,mul_pow,mul_pow]; ring

/-- A normalized root with an integral root of the local unit factor has
bounded denominators after multiplication by the common clearing series.
The scalar is explicitly the ratio of the two polynomial constant terms. -/
theorem RadicalPair.clear_root {R : Type*} [CommRing R]
    {z : (Weierstrass.Frac p)ˣ} {n : ℕ} (hn : 0 < n) (H : RadicalPair (fractionReduction z) n)
    (j : ℤ_[p] →+* R) (i : R →+* K) (inj : Function.Injective (i.comp j))
    (G S : PowerSeries K) (hG : NormalizedExpansion z (i.comp j) G)
    (s0 : constantCoeff S = 1) (sp : S^n = G) (U : PowerSeries R) (u0 : constantCoeff U = 1)
    (up : U^n = map j (Weierstrass.unitPart z).val) (F : PowerSeries R)
    (den : map j (H.den : Weierstrass.Series p) ∣ F) :
    ∃ c : K, c ≠ 0 ∧ ∃ W : PowerSeries R, map i F * S = C c * map i W := by
  let : CharZero K := charZero_of_injective_ringHom (f := i.comp j) inj
  let k := i.comp j
  let A := map j (H.num : Weierstrass.Series p)
  let B := map j (H.den : Weierstrass.Series p)
  let c := k (H.den.coeff 0) / k (H.num.coeff 0)
  have a0 : k (H.num.coeff 0) ≠ 0 := (map_ne_zero_iff k inj).mpr H.numZero
  have b0 : k (H.den.coeff 0) ≠ 0 := (map_ne_zero_iff k inj).mpr H.denZero
  have comp (f : Weierstrass.Series p) : map i (map j f) = map k f := by ext; simp [k]
  have aa : map i A = map k (H.num : Weierstrass.Series p) := comp _
  have bb : map i B = map k (H.den : Weierstrass.Series p) := comp _
  have cc : constantCoeff (map i U) = 1 := by change i (constantCoeff U) = 1; rw [u0,map_one]
  have hu : (map i U)^n = map k (Weierstrass.unitPart z).val := by rw [← map_pow,up,comp]
  have an : constantCoeff (map i A) = k (H.num.coeff 0) := aa ▸ polynomial_constant k H.num
  have bn : constantCoeff (map i B) = k (H.den.coeff 0) := bb ▸ polynomial_constant k H.den
  have lc : c * k (H.num.coeff 0) = k (H.den.coeff 0) := div_mul_cancel₀ _ a0
  have e : S * map i B = C c * map i A * map i U := by
    apply RootDenominators.eq_of_pow_of_constant hn
    · rw [map_mul,map_mul,map_mul,s0,constantCoeff_C,an,bn,lc,cc,one_mul,mul_one]
    · rw [map_mul,map_mul,constantCoeff_C,an,cc,lc,mul_one]; exact b0
    · rw [mul_pow,sp,mul_pow,hu,aa,bb]
      exact H.expansion k inj G hG
  obtain ⟨T,hT⟩ := den
  refine ⟨c,div_ne_zero b0 a0, T * (A*U),?_⟩
  change F = B*T at hT
  calc map i F * S = map i T * (S * map i B) := by rw [hT,map_mul]; ring
       _ = _ := by rw [e,map_mul,map_mul]; ring


private theorem translated_power_identity {F : Type*} [CommRing F] [IsDomain F]
    (T : F →+* F) (n : ℕ) (G S A B c V U : F) (hc : c ≠ 0) (hv : V ≠ 0)
    (tc : T c = c) (base : G*B^n = (c*A)^n * V) (branch : S^n * G = T G)
    (unit : T V = V * U^n) :
    S^n * (T B * A)^n = ((T A * B)*U)^n := by
  have tr := congrArg T base
  simp only [map_mul,map_pow,tc,unit] at tr
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n hc) hv)
  calc _ = (S^n * (T B)^n) * ((c*A)^n * V) := by ring
       _ = (S^n * G) * (T B)^n * B^n := by rw [← base]; ring
       _ = _ := by rw [branch,tr]; ring

/-- The two normalized polynomial constants cancel between a root and its
translate. Multiplication by the clearing series and its translate gives an
integral expansion, even at primes dividing the degree of the radical. -/
theorem RadicalPair.clear_translate {R : Type*} [CommRing R]
    {z : (Weierstrass.Frac p)ˣ} {n : ℕ} (hn : 0 < n) (H : RadicalPair (fractionReduction z) n)
    (j : ℤ_[p] →+* R) (i : R →+* K) (inj : Function.Injective (i.comp j))
    (G S : PowerSeries K) (hG : NormalizedExpansion z (i.comp j) G) (ζ : R)
    (s0 : constantCoeff S = 1) (sp : S^n * G = rescale (i ζ) G)
    (U : PowerSeries R) (u0 : constantCoeff U = 1)
    (up : rescale ζ (map j (Weierstrass.unitPart z).val) = map j (Weierstrass.unitPart z).val * U^n)
    (F : PowerSeries R) (da : map j (H.num : Weierstrass.Series p) ∣ F)
    (db : map j (H.den : Weierstrass.Series p) ∣ F) :
    ∃ W : PowerSeries R, map i W = map i (F*rescale ζ F) * S := by
  let : CharZero K := charZero_of_injective_ringHom (f := i.comp j) inj
  let k := i.comp j
  let A := map j (H.num : Weierstrass.Series p)
  let B := map j (H.den : Weierstrass.Series p)
  let V := map j (Weierstrass.unitPart z).val
  let c := k (H.den.coeff 0) / k (H.num.coeff 0)
  have a0 : k (H.num.coeff 0) ≠ 0 := (map_ne_zero_iff k inj).mpr H.numZero
  have b0 : k (H.den.coeff 0) ≠ 0 := (map_ne_zero_iff k inj).mpr H.denZero
  have sc : rescale (i ζ) (C c) = C c := by
    ext m
    rcases m with _ | m <;> simp
  have comp (f : Weierstrass.Series p) : map i (map j f) = map k f := by ext; simp [k]
  have expn : G * (map i B)^n = (C c * map i A)^n * map i V := by
    simpa only [A,B,V,comp] using H.expansion k inj G hG
  have tr : rescale (i ζ) (map i V) = map i V * (map i U)^n := by
    rw [rescale_map]
    simpa only [map_mul,map_pow] using congrArg (map i) up
  have vn : map i V ≠ 0 := (((Weierstrass.unitPart z).isUnit.map (map j)).map (map i)).ne_zero
  apply RootDenominators.clear_translated_root i hn S A B U F ζ s0 u0 _ _ _ da db
  · change k (constantCoeff (H.num : Weierstrass.Series p)) ≠ 0
    simpa only [← coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe] using a0
  · change k (constantCoeff (H.den : Weierstrass.Series p)) ≠ 0
    simpa only [← coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe] using b0
  · simpa only [map_mul,← rescale_map] using
      translated_power_identity (rescale (i ζ)) n G S (map i A) (map i B) (C c) (map i V) (map i U)
        ((map_ne_zero_iff C C_injective).mpr (div_ne_zero b0 a0)) vn sc expn sp tr

end OggCES.J0.PadicDisc
