import OggCES.GlobalBranchBounds
import OggCES.AlgebraicRootExpansion
import OggCES.TranslatedClearingForm

/-! For a chosen meromorphic root at a cusp, descend the normalized Taylor
series, change to the common cusp parameter, and adjoin its leading coefficient
to a number field bounding all coefficients of the cleared Laurent expansion. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries Filter
open scoped NumberField Polynomial Topology IntermediateField

variable {N ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K] [NumberField K]

/-- One embedded number field and one positive rational integer suffice for
every coefficient. -/
def ComplexBound (F : PowerSeries ℂ) : Prop :=
  ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∃ M : ℕ, 0 < M ∧
    ∃ W : PowerSeries (integralClosure ℤ E), map (E.val.toRingHom.comp (algebraMap _ E)) W = M • F

private theorem multiple_integral {c : ℂ} (alg : IsAlgebraic ℚ c) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * c) := by
  obtain ⟨z,hz,hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr alg).exists_integral_multiple
  cases z with
  | ofNat d =>
    exact ⟨d, Nat.pos_of_ne_zero (by rintro rfl; exact hz rfl), by simpa [zsmul_eq_mul] using hi⟩
  | negSucc d =>
    refine ⟨d+1,Nat.succ_pos _,?_⟩
    have eqn : ((d+1 : ℕ) : ℂ)*c = -((Int.negSucc d) • c) := by push_cast; simp [zsmul_eq_mul, Int.negSucc_eq]; ring
    rw [eqn]
    exact hi.neg

private theorem complexBound_of_integral (ι : K →ₐ[ℚ] ℂ) {F : PowerSeries K}
    {M : ℕ} (hM : 0 < M) (W : PowerSeries (𝓞 K)) (hw : map (algebraMap _ K) W = M • F)
    (c : ℂ) (alg : IsAlgebraic ℚ c) {w : ℕ} (hn : w ≠ 0) :
    ComplexBound (C c * expand w hn (map ι.toRingHom F)) := by
  let E := ι.fieldRange ⊔ ℚ⟮c⟯
  let _ : FiniteDimensional ℚ ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional ℚ ℚ⟮c⟯ := IntermediateField.adjoin.finiteDimensional alg.isIntegral
  have hc : c ∈ E := (show ℚ⟮c⟯ ≤ E from le_sup_right) (IntermediateField.mem_adjoin_simple_self ℚ c)
  have mem (v : K) : ι v ∈ E := (show ι.fieldRange ≤ E from le_sup_left) (show ι v ∈ ι.fieldRange from ⟨v,rfl⟩)
  obtain ⟨d,hd,hi⟩ := multiple_integral alg
  let D : E := ⟨(d:ℂ)*c,E.mul_mem (E.natCast_mem _) hc⟩
  let ci : integralClosure ℤ E := ⟨D, (isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom Subtype.val_injective).mp hi⟩
  let j : 𝓞 K →+* E := (ι.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict E.toSubfield.toSubring (fun v ↦ mem v)
  let ji : 𝓞 K →+* integralClosure ℤ E := j.codRestrict _ (fun v ↦
    (isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom Subtype.val_injective).mp
      (v.property.map ι.toRingHom.toIntAlgHom))
  let i := E.val.toRingHom.comp (algebraMap (integralClosure ℤ E) E)
  have compat : map i (map ji W) = map ι.toRingHom (map (algebraMap (𝓞 K) K) W) := by ext; simp only [coeff_map]; rfl
  refine ⟨E,inferInstance,d*M,Nat.mul_pos hd hM, C ci * expand w hn (map ji W),?_⟩
  change PowerSeries.map i _ = _
  rw [map_mul,map_C,map_expand,compat,hw,map_nsmul,map_nsmul,mul_smul]
  change C ((d : ℂ)*c) * (M • _) = _
  simp only [map_mul,map_natCast,nsmul_eq_mul]
  ring

/-- The displayed integral series is the analytic unit of the cleared Laurent
expansion at the chosen width. Its Laurent shift is the explicitly computed t. -/
def BoundedGerm (Y : ℂ → ℂ) (ℓ : ℕ) (b : ℤ) (a : ℂ) (clearing : PowerSeries ℂ) : Prop :=
  ∃ (t : ℤ) (c : ℂ) (U : ℂ → ℂ), (ℓ : ℤ) * t = b ∧ c^ℓ = a ∧
    AnalyticAt ℂ U 0 ∧ U 0 = 1 ∧ (Y =ᶠ[𝓝[≠] 0] fun q ↦ q^t * c * U q) ∧
    (∀ i, IsAlgebraic ℚ (c * (taylorAtZero U).coeff i)) ∧ ComplexBound (C c * (clearing * taylorAtZero U))

omit [Fact ℓ.Prime] in
/-- Identify the normalized unit of the given meromorphic radical with a prescribed
formal root and transfer the global coefficient bound to the actual analytic germ. -/
theorem bounded_germ_of_global_bound (ι : K →ₐ[ℚ] ℂ) (hn : 0 < ℓ) {w : ℕ} (hw : w ≠ 0)
    (S B F : PowerSeries K) (s₀ : constantCoeff S = 1) (sp : S^ℓ = B)
    {Y A : ℂ → ℂ} (mer : MeromorphicAt Y 0) (hA : AnalyticAt ℂ A 0) (A₀ : A 0 = 1)
    (b : ℤ) (a : K) (ha : a ≠ 0) (hp : map ι.toRingHom (expand w hw B) = taylorAtZero A)
    (rad : Y^ℓ =ᶠ[𝓝[≠] 0] fun q ↦ q^b * ι a * A q)
    (bounds : ∃ M : ℕ, 0 < M ∧ ∃ W : PowerSeries (𝓞 K), map (algebraMap _ K) W = M • (F*S)) :
    BoundedGerm Y ℓ b (ι a) (expand w hw (map ι.toRingHom F)) := by
  obtain ⟨t,c,U,T,ot,cp,hu,U₀,yu,tU,tp⟩ := RootExpansion.root_laurent ι.toRingHom hn mer hA A₀ b a ha _ hp rad
  have t₀ : constantCoeff T = 1 := by
    apply ι.injective
    change constantCoeff (map ι.toRingHom T) = ι 1
    rw [tU,← coeff_zero_eq_constantCoeff_apply]; simp [taylorAtZero,U₀]
  have te : T = expand w hw S := RootDenominators.eq_of_pow_of_constant hn
    (by simp [s₀,t₀]) (by simp [s₀]) (by rw [tp,← map_pow,sp])
  obtain ⟨M,hM,W,hW⟩ := bounds
  have alg := IsAlgebraic.of_pow hn (cp ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom ι)
  refine ⟨t,c,U,ot,cp,hu,U₀,yu,fun i ↦ ?_,?_⟩
  · rw [← tU,coeff_map]
    exact isAlgebraic_iff_isIntegral.mpr (alg.isIntegral.mul
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (T.coeff i)).algHom ι).isIntegral)
  rw [← tU,te,map_expand]
  simpa only [map_mul] using complexBound_of_integral ι hM W hW c alg hw

omit [Fact ℓ.Prime] in
/-- A normalized unit power series in characteristic zero has a normalized n-th root. -/
theorem normalized_root {R : Type*} [Field R] [CharZero R] (hn : 0 < ℓ)
    (B : PowerSeries R) (hB : constantCoeff B = 1) :
    ∃ S : PowerSeries R, constantCoeff S = 1 ∧ S^ℓ = B := by
  obtain ⟨S,s₀,sp⟩ := LocalRoot.exists_root_of_isUnit ℓ hn
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne' : (ℓ:R) ≠ 0)) B hB
  exact ⟨S,s₀,sp⟩

/-- At a cusp of width w the normalized unit is a series in qʷ. The zero
pattern at ℓ supplies the wild unit root used in the global coefficient bound. -/
theorem bounded_single_germ (ι : K →ₐ[ℚ] ℂ) (hN : N ≠ 0) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hN x ℓ) (P₀ : ℤ[X]) (p₀ : P₀ ≠ 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (pattern : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0)
    {w : ℕ} (hw : w ≠ 0) {Y A : ℂ → ℂ} (mer : MeromorphicAt Y 0) (hA : AnalyticAt ℂ A 0) (A₀ : A 0 = 1)
    (b : ℤ) (a : K) (ha : a ≠ 0)
    (hp : map ι.toRingHom (expand w hw (map (Rat.castHom K) G)) = taylorAtZero A)
    (rad : Y^ℓ =ᶠ[𝓝[≠] 0] fun q ↦ q^b * ι a * A q) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P₀ ∣ P ∧ BoundedGerm Y ℓ b (ι a)
      (expand w hw (map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P))) := by
  let hn := (Fact.out : ℓ.Prime).pos
  obtain ⟨S,s₀,sp⟩ := normalized_root hn (map (Rat.castHom K) G)
    (show Rat.castHom K (constantCoeff G) = 1 by rw [hG.1,map_one])
  have wild := (EulerRoot.padic_root_iff_pattern_zero ℓ _ (Weierstrass.constant_unitPart _)).mpr pattern
  obtain ⟨P,pn,pd,bound⟩ := bounded_single_branch hN x nx divisor P₀ p₀ G hG S s₀ sp wild
  have h := bounded_germ_of_global_bound ι hn hw S _ _ s₀ sp mer hA A₀ b a ha hp rad bound
  have scalar (F : PowerSeries ℤ) :
      map ι.toRingHom (map (Int.castRingHom K) F) = map (Int.castRingHom ℂ) F := by ext; simp
  exact ⟨P,pn,pd,by simpa only [scalar] using h⟩

/-- The normalized Fourier series of the translated quotient, reconstructed from
the actual phase and the unit series of the original function. -/
def translatedUnit (ζ : K) (V : PowerSeries K) (v₀ : constantCoeff V = 1) : PowerSeries K :=
  rescale ζ V * ((isUnit_iff_constantCoeff.mpr (v₀ ▸ isUnit_one)).unit⁻¹ : (PowerSeries K)ˣ).val

omit [NumberField K] in
theorem translatedUnit_spec (ζ : K) (V : PowerSeries K) (v₀ : constantCoeff V = 1) :
    constantCoeff (translatedUnit ζ V v₀) = 1 ∧ translatedUnit ζ V v₀ * V = rescale ζ V := by
  let u := (isUnit_iff_constantCoeff.mpr (v₀ ▸ isUnit_one)).unit
  have e : u.val = V := IsUnit.unit_spec _
  have den : (u⁻¹).val * V = 1 := by rw [← e]; exact u.inv_val
  have eval := congrArg constantCoeff den
  simp only [map_mul,v₀,mul_one,map_one] at eval
  change constantCoeff (rescale ζ V * (u⁻¹).val) = 1 ∧ (rescale ζ V * (u⁻¹).val) * V = _
  rw [map_mul,eval,mul_one,mul_assoc,den,mul_one,← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,v₀]
  trivial

theorem bounded_translated_germ (ι : K →ₐ[ℚ] ℂ) (hN : N ≠ 0) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hN x ℓ) (P₀ : ℤ[X]) (p₀ : P₀ ≠ 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G) {r : ℕ} (hr : r ≠ 0)
    (ζ : 𝓞 K) (hζ : ι (ζ:K) = RationalTranslation.phase r)
    (supported : ∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) m = 0)
    {w : ℕ} (hw : w ≠ 0) {Y A : ℂ → ℂ} (mer : MeromorphicAt Y 0) (hA : AnalyticAt ℂ A 0) (A₀ : A 0 = 1)
    (b : ℤ) (a : K) (ha : a ≠ 0)
    (hp : map ι.toRingHom (expand w hw (translatedUnit (ζ:K) (map (Rat.castHom K) G)
      (show Rat.castHom K (constantCoeff G) = 1 by rw [hG.1,map_one]))) = taylorAtZero A)
    (rad : Y^ℓ =ᶠ[𝓝[≠] 0] fun q ↦ q^b * ι a * A q) :
    ∃ P : ℤ[X], P ≠ 0 ∧ P₀ ∣ P ∧
      let F := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
      BoundedGerm Y ℓ b (ι a) (expand w hw (F * rescale (RationalTranslation.phase r) F)) := by
  let hn := (Fact.out : ℓ.Prime).pos
  let V := map (Rat.castHom K) G
  have v₀ : constantCoeff V = 1 := show Rat.castHom K (constantCoeff G) = 1 by rw [hG.1,map_one]
  obtain ⟨b₀,bv⟩ := translatedUnit_spec (ζ:K) V v₀
  obtain ⟨S,s₀,sp⟩ := normalized_root hn _ b₀
  have branch : S^ℓ * V = rescale (ζ:K) V := sp ▸ bv
  obtain ⟨v,H,_,h₀,eqn⟩ := EulerRoot.padic_factor_of_supported_pattern ℓ r hr _
    (Weierstrass.constant_unitPart (fourierUnit ℓ x nx)) (fun i hi ↦ supported (i+1) (Nat.succ_pos _) hi)
  have phase : ζ^r = 1 := by
    apply Subtype.val_injective
    apply ι.injective
    change ι ((ζ:K)^r) = ι 1
    rw [map_pow,hζ,map_one]
    exact (RationalTranslation.phase_primitive (Nat.pos_of_ne_zero hr)).pow_eq_one
  obtain ⟨P,pn,pd,bound⟩ := bounded_translated_branch hN x nx divisor P₀ p₀ G hG hr ζ phase S s₀ branch ⟨v,H,h₀,eqn⟩
  have h := bounded_germ_of_global_bound ι hn hw S _ _ s₀ sp mer hA A₀ b a ha hp rad bound
  have comp (F : PowerSeries ℤ) : map ι.toRingHom (map (algebraMap (𝓞 K) K) (map (Int.castRingHom (𝓞 K)) F)) =
      map (Int.castRingHom ℂ) F := by ext; simp
  refine ⟨P,pn,pd,?_⟩
  simpa only [map_mul,← rescale_map,comp,show ι.toRingHom (algebraMap (𝓞 K) K ζ) = RationalTranslation.phase r from hζ] using h

/-- An algebraic leading term and the translation phase always share an
embedded number field, and the phase belongs to its ring of integers. -/
theorem exists_phase_field (a : ℂ) (algebraic : IsAlgebraic ℚ a) {r : ℕ} (hr : 0 < r) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ a ∈ E ∧
      ∃ ζ : integralClosure ℤ E, E.val (ζ : E) = RationalTranslation.phase r := by
  let z := RationalTranslation.phase r
  let E := ℚ⟮a⟯ ⊔ ℚ⟮z⟯
  have zi : IsIntegral ℤ z := (RationalTranslation.phase_primitive hr).isIntegral hr
  let _ : FiniteDimensional ℚ ℚ⟮a⟯ := IntermediateField.adjoin.finiteDimensional algebraic.isIntegral
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional (zi.tower_top (A := ℚ))
  have za : z ∈ E := (show ℚ⟮z⟯ ≤ E from le_sup_right) (IntermediateField.mem_adjoin_simple_self ℚ z)
  let u : E := ⟨z,za⟩
  let ζ : integralClosure ℤ E := ⟨u,(isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom Subtype.val_injective).mp zi⟩
  exact ⟨E,inferInstance,(show ℚ⟮a⟯ ≤ E from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ a),ζ,rfl⟩

end OggCES.J0.PadicDisc

