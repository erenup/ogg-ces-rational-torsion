module

public import OggCES.CyclotomicTranslations
public import OggCES.ReflectedFourierForms

/-! Actual complex conjugation on the arithmetic congruence Fourier tower,
including functions with interior poles, and its action on parabolic characters. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open Function Filter Complex PowerSeries UpperHalfPlane ModularForm TraceCongruence ReflectedFourier CongruenceSubgroup
open scoped Topology MatrixGroups ComplexConjugate

abbrev complexConjugation : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv

private theorem conjugate_matrix_gamma {m : ℕ} {g : SL(2,ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma m) :
    conjugateMatrix g ∈ CongruenceSubgroup.Gamma m := by
  obtain ⟨a,b,c,d⟩ := Gamma_mem.mp hg
  apply Gamma_mem.mpr
  refine ⟨a,?_,?_,d⟩
  · change ((-(g 0 1) : ℤ) : ZMod m) = 0
    simp [b]
  · change ((-(g 1 0) : ℤ) : ZMod m) = 0
    simp [c]

/-- Reflection preserves the same principal congruence level and reflects
all interior meromorphic germs and all cusp parameters. -/
theorem congruence_reflect {f : ℍ → ℂ} (sf : IsCongruenceMeromorphicFunction f) :
    IsCongruenceMeromorphicFunction (f ∣[(0:ℤ)] J) := by
  obtain ⟨⟨m,hm,inv⟩,mer,cusps⟩ := sf
  refine ⟨⟨m,hm,fun g hg ↦ ?_⟩,fun z ↦ ?_,fun g ↦ ?_⟩
  · rw [slash_exchange,inv _ (conjugate_matrix_gamma hg)]
  · have h := mer (J • z)
    rw [coe_J_smul] at h
    have raw : MeromorphicAt ((f ∘ ofComplex) ∘ (fun t : ℂ ↦ -t)) (conj (z:ℂ)) :=
      h.comp_analyticAt (g := fun t : ℂ ↦ -t) (by fun_prop)
    have mirrored := conjugate_meromorphic raw
    rw [starRingEnd_self_apply] at mirrored
    apply mirrored.congr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with q hq
    simp only [comp_apply,slash_J]
    congr 2
    apply UpperHalfPlane.ext
    have pos : 0 < (-conj q).im := by simpa using (show 0 < q.im from hq)
    rw [ofComplex_apply_of_im_pos pos,coe_J_smul,ofComplex_apply_of_im_pos hq]
  · rw [slash_exchange]
    obtain ⟨w,hw,H,hH,e⟩ := cusps (conjugateMatrix g)
    exact ⟨w,hw,conj ∘ H ∘ conj,by simpa using conjugate_meromorphic hH,fun z ↦ by
      rw [slash_J,e,qParam_reflect]; rfl⟩

def conjugateSeries : PowerSeries ℂ ≃+* PowerSeries ℂ :=
  RingEquiv.ofRingHom (map (starRingEnd ℂ)) (map (starRingEnd ℂ))
    (by ext s i; simp) (by ext s i; simp)

/-- The same coefficient action at one finite width, before passage to rational exponents. -/
def conjugateFraction : Laurent ≃+* Laurent :=
  IsFractionRing.ringEquivOfRingEquiv conjugateSeries

@[simp] theorem conjugateFraction_series (S : PowerSeries ℂ) :
    conjugateFraction (algebraMap _ Laurent S) = algebraMap _ Laurent (map (starRingEnd ℂ) S) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

private theorem conjugate_taylor (U : ℂ → ℂ) :
    taylorAtZero (conj ∘ U ∘ conj) = map (starRingEnd ℂ) (taylorAtZero U) := by
  have derivs (n : ℕ) : iteratedDeriv n (conj ∘ U ∘ conj) = conj ∘ iteratedDeriv n U ∘ conj := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ,iteratedDeriv_succ,ih,deriv_conj_conj]
  ext n
  simp [taylorAtZero,derivs]

theorem Represents.reflect {w : ℕ} {f : ℍ → ℂ} {x : Laurent} (rep : Represents w f x) :
    Represents w (f ∣[(0:ℤ)] J) (conjugateFraction x) := by
  obtain ⟨Y,U,t,c,atCusp,hU,h0,values,alg,rfl⟩ := rep
  have mapP : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_conj.continuousAt (x := (0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q nq
      exact (map_ne_zero (starRingEnd ℂ)).mpr (show q ≠ 0 from nq)
  refine ⟨conj ∘ Y ∘ conj,conj ∘ U ∘ conj,t,conj c,fun z ↦ ?_,
    by simpa using conjugate_analytic hU,by simp [h0],?_,fun i ↦ ?_,?_⟩
  · rw [slash_J,atCusp,qParam_reflect]
    rfl
  · filter_upwards [mapP.eventually values] with q e
    simpa [Function.comp_apply] using congrArg (conj : ℂ → ℂ) e
  · rw [conjugate_taylor,coeff_map,← map_mul]
    exact (alg i).algHom (complexConjugation.toRingHom.toRatAlgHom)
  · simp [laurent,conjugate_taylor]

theorem embed_conjugate {w : ℕ} (hw : 0 < w) (x : Laurent) :
    coefficientEquiv complexConjugation (embedAt hw x) = embedAt hw (conjugateFraction x) := by
  have e (S : PowerSeries ℂ) : coefficientEquiv complexConjugation (seriesAt hw S) =
      seriesAt hw (map (starRingEnd ℂ) S) := by
    ext q
    change conj ((seriesAt hw S).coeff q) = _
    by_cases h : ∃ n : ℕ, (n:ℚ)/w = q
    · obtain ⟨n,rfl⟩ := h
      simp only [series_coeff,coeff_map]
    · have hh : ∀ n : ℕ, (n:ℚ)/w ≠ q := by simpa using h
      rw [series_coeff_zero hw _ _ hh,series_coeff_zero hw _ _ hh,map_zero]
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) x
  simp only [map_div₀,conjugateFraction_series,embed_series,e]

theorem atLevel_conjugate {w : ℕ} (hw : 0 < w) {x : PuiseuxAmbient} (hx : x ∈ atLevel hw) :
    coefficientEquiv complexConjugation x ∈ atLevel hw := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [embed_conjugate]
  refine ⟨_,?_,rfl⟩
  have incl : fieldAtWidth w ≤ (fieldAtWidth w).comap conjugateFraction.toRingHom := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨f,sf,rep⟩
    exact Subfield.subset_closure ⟨_,congruence_reflect sf,rep.reflect⟩
  exact incl hy

theorem tower_conjugate {x : PuiseuxAmbient} (hx : x ∈ tower) :
    coefficientEquiv complexConjugation x ∈ tower := by
  obtain ⟨w,hw⟩ := mem_tower.mp hx
  exact mem_tower.mpr ⟨w,atLevel_conjugate _ hw⟩

/-- Complex conjugation on the whole tower is simultaneous at every width. -/
def towerConjugation : tower ≃+* tower where
  toFun x := ⟨_,tower_conjugate x.property⟩
  invFun x := ⟨_,tower_conjugate x.property⟩
  left_inv x := by apply Subtype.ext; ext a; exact starRingEnd_self_apply (x.val.coeff a)
  right_inv x := by apply Subtype.ext; ext a; exact starRingEnd_self_apply (x.val.coeff a)
  map_add' _ _ := Subtype.ext (map_add (coefficientEquiv _) _ _)
  map_mul' _ _ := Subtype.ext (map_mul (coefficientEquiv _) _ _)

@[simp] theorem towerConjugation_involutive (x : tower) : towerConjugation (towerConjugation x) = x :=
  towerConjugation.left_inv x

theorem conjugateCharacter_inverse (χ : cuspCharacters) : galoisCharacter complexConjugation χ = χ⁻¹ := by
  apply Subtype.ext
  apply DFunLike.ext
  intro q
  apply Units.ext
  let a := Multiplicative.toAdd q
  have ex : q^a.den = (Multiplicative.ofAdd (1:ℚ))^a.num := by
    apply Multiplicative.toAdd.injective
    simp [a,nsmul_eq_mul,zsmul_eq_mul]
  have root : (χ.val q : ℂ)^a.den = 1 := by
    have e : χ.val (q^a.den) = χ.val ((Multiplicative.ofAdd (1:ℚ))^a.num) := congrArg χ.val ex
    rw [map_pow,map_zpow,χ.property,one_zpow] at e
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val e
  change conj (χ.val q : ℂ) = ((χ.val q : ℂˣ)⁻¹ : ℂˣ)
  rw [Units.val_inv_eq_inv_val]
  exact (RCLike.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one root a.den_ne_zero)).symm

/-- Conjugation reverses the parabolic characters on actual congruence
functions, giving the semidirect-product relation internally in the tower. -/
theorem towerConjugation_twist (χ : cuspCharacters) (x : tower) :
    towerConjugation (towerAutomorphism χ x) = towerAutomorphism χ⁻¹ (towerConjugation x) := by
  apply Subtype.ext
  rw [← conjugateCharacter_inverse χ]
  exact coefficient_conjugates_translation complexConjugation χ x

end OggCES.J0.CongruenceFourier
