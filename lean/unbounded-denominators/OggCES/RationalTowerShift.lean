module
public import OggCES.OrdinaryTowerRoot
public import OggCES.CongruenceTowerTranslation

/-! Rational translation on the entire arithmetic Fourier tower. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function Filter PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceSubgroup
open scoped Topology MatrixGroups

def rationalCharacter (r : ℕ) : Character where
  toFun x := translationCharacter (Multiplicative.ofAdd (x.toAdd / (r:ℚ)))
  map_one' := by change translationCharacter (Multiplicative.ofAdd ((0:ℚ)/r)) = 1; simp
  map_mul' x y := by
    change translationCharacter (Multiplicative.ofAdd ((x.toAdd+y.toAdd)/r)) = _*_
    rw [add_div]
    exact translationCharacter.map_mul _ _

def rationalPhase {w r : ℕ} (hw : 0 < w) (hr : 0 < r) : ℂˣ :=
  Units.mk0 (RationalTranslation.phase (w*r))
    ((RationalTranslation.phase_primitive (Nat.mul_pos hw hr)).ne_zero (Nat.mul_pos hw hr).ne')

theorem rationalCharacter_width {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (n : ℕ) :
    (rationalCharacter r (Multiplicative.ofAdd ((n:ℚ)/w)):ℂ) = (rationalPhase hw hr:ℂ)^n := by
  change (translationCharacter (Multiplicative.ofAdd ((n:ℚ)/w/r)):ℂ) = RationalTranslation.phase (w*r)^n
  rw [div_div,← Nat.cast_mul]
  exact char_at_width n

private theorem rational_param {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (z : ℍ) :
    Periodic.qParam w (((r:ℝ)⁻¹ +ᵥ z : ℍ):ℂ) = (rationalPhase hw hr:ℂ)*Periodic.qParam w z := by
  simp only [coe_vadd,Periodic.qParam,rationalPhase,Units.val_mk0,RationalTranslation.phase,
    Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast,Nat.cast_mul,Complex.ofReal_mul,div_one,← Complex.exp_add]
  congr 1
  field_simp

theorem Represents.rational_translate {w r : ℕ} (hw : 0 < w) (hr : 0 < r) {f : ℍ → ℂ} {x : Laurent}
    (rep : Represents w f x) : Represents w (RationalTranslation.translate r f) (rotate (rationalPhase hw hr) x) := by
  obtain ⟨Y,U,t,c,hY,hU,U₀,vY,alg,rfl⟩ := rep
  let u := rationalPhase hw hr
  have nz : (u:ℂ) ≠ 0 := u.ne_zero
  have au : IsAlgebraic ℚ (u:ℂ) := IsAlgebraic.of_pow (Nat.mul_pos hw hr)
    (by change IsAlgebraic ℚ (RationalTranslation.phase (w*r)^(w*r))
        rw [(RationalTranslation.phase_primitive (Nat.mul_pos hw hr)).pow_eq_one]
        exact isAlgebraic_one)
  have hV : AnalyticAt ℂ (fun q : ℂ ↦ U (u*q)) 0 :=
    hU.comp_of_eq (f := fun q : ℂ ↦ u*q) (analyticAt_const.mul analyticAt_id) (mul_zero _)
  have ts := PadicDisc.taylor_at_phase hU nz
  refine ⟨fun q ↦ Y (u*q),fun q ↦ U (u*q),t,(u:ℂ)^t*c,fun z ↦ ?_,hV,by simpa using U₀,?_,?_,?_⟩
  · simp only [RationalTranslation.translate,hY,rational_param hw hr]
    rfl
  · have hm : Tendsto (fun q : ℂ ↦ u*q) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · conv_rhs => rw [← mul_zero (u:ℂ)]
        exact (continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q nq
        exact mul_ne_zero nz nq
    filter_upwards [hm.eventually vY] with q eqn
    rw [eqn,mul_zpow]
    ring
  · intro i
    rw [ts,coeff_rescale]
    let E := algebraicClosure ℚ ℂ
    have hu : (u:ℂ) ∈ E := mem_algebraicClosure_iff.mpr au
    have hc : c * (taylorAtZero U).coeff i ∈ E := mem_algebraicClosure_iff.mpr (alg i)
    apply mem_algebraicClosure_iff.mp
    have mem := E.mul_mem (E.toSubfield.zpow_mem hu t) (E.mul_mem (E.pow_mem hu i) hc)
    convert mem using 1
    simp only [zpow_natCast]
    ring
  · have rc (v : ℂ) : rescale (u:ℂ) (C v) = C v := by
      ext i
      cases i <;> simp [coeff_rescale,coeff_C]
    let k := (algebraMap (PowerSeries ℂ) Laurent).comp (C : ℂ →+* PowerSeries ℂ)
    have cz : k ((u:ℂ)^t) = (k u)^t := map_zpow₀ k _ _
    change algebraMap (PowerSeries ℂ) Laurent (C ((u:ℂ)^t)) = _ at cz
    change rotate u (laurent t c (taylorAtZero U)) = laurent t ((u:ℂ)^t*c) _
    simp only [laurent,map_mul,map_zpow₀,rotate_series,rescale_X,rc,ts,mul_zpow,cz]
    dsimp only [k,RingHom.comp_apply]
    ring

theorem series_rational_rotated {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (S : PowerSeries ℂ) :
    twistEquiv (rationalCharacter r) (seriesAt hw S) = seriesAt hw (rescale (rationalPhase hw hr:ℂ) S) := by
  ext q
  change ((rationalCharacter r) (Multiplicative.ofAdd q):ℂ)*(seriesAt hw S).coeff q = _
  by_cases h : ∃ n : ℕ, (n:ℚ)/w=q
  · obtain ⟨n,rfl⟩ := h
    rw [rationalCharacter_width,series_coeff,series_coeff,coeff_rescale]
  · have no : ∀ n : ℕ, (n:ℚ)/w ≠ q := by simpa using h
    rw [series_coeff_zero hw _ _ no,series_coeff_zero hw _ _ no,mul_zero]

theorem embed_rational_rotate {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (x : Laurent) :
    twistEquiv (rationalCharacter r) (embedAt hw x) = embedAt hw (rotate (rationalPhase hw hr) x) := by
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) x
  simp only [map_div₀,rotate_series,embed_series,series_rational_rotated hw hr]

theorem congruence_rational_translate {r : ℕ} (hr : 0 < r) {f : ℍ → ℂ}
    (hf : IsCongruenceMeromorphicFunction f) : IsCongruenceMeromorphicFunction (RationalTranslation.translate r f) := by
  have slash (g : SL(2,ℤ)) (f : ℍ → ℂ) : f ∣[(0:ℤ)] g = fun z ↦ f (g • z) := by
    funext z
    simp [SL_slash_apply]
  have c : ComplexFourier.AtAllCusps f := fun g ↦ by simpa only [slash] using hf.2.2 g
  refine ⟨RationalTranslation.congruence_translate hr hf.1,fun z ↦ ?_,fun g ↦ by
    simpa only [slash] using c.translate hr g⟩
  let u : ℝ := (r:ℝ)⁻¹
  have hm : MeromorphicAt (f ∘ ofComplex) ((u:ℂ)+(z:ℂ)) := hf.2.1 (u +ᵥ z)
  have hc : MeromorphicAt ((f ∘ ofComplex) ∘ (fun q : ℂ ↦ (u:ℂ)+q)) (z:ℂ) :=
    hm.comp_analyticAt (g := fun q : ℂ ↦ (u:ℂ)+q) (analyticAt_const.add analyticAt_id)
  apply hc.congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t ht
  have ht' : 0 < ((u:ℂ)+t).im := by simpa using ht
  change f (ofComplex ((u:ℂ)+t)) = f (u +ᵥ ofComplex t)
  congr 1
  apply UpperHalfPlane.ext
  simp [coe_vadd,ofComplex_apply_of_im_pos ht,ofComplex_apply_of_im_pos ht']

def TowerGenerator.rationalTranslate (i : TowerGenerator) {r : ℕ} (hr : 0 < r) : TowerGenerator :=
  ⟨i.width,_,congruence_rational_translate hr i.modular,_,i.represents.rational_translate i.width.property hr⟩

theorem TowerGenerator.rationalTranslate_value (i : TowerGenerator) {r : ℕ} (hr : 0 < r) :
    twistEquiv (rationalCharacter r) i.value.val = (i.rationalTranslate hr).value.val :=
  embed_rational_rotate i.width.property hr i.fourier

/-- Translation by 1/r, with the coefficientwise action on every rational exponent. -/
def rationalShift {r : ℕ} (hr : 0 < r) : tower →+* tower :=
  (twistHom (rationalCharacter r) |>.comp tower.subtype).codRestrict tower fun a ↦ by
    rw [← representative_value a]
    exact ((towerRepresentative a).rationalTranslate_value hr) ▸ ((towerRepresentative a).rationalTranslate hr).value.property

theorem rationalShift_generator {r : ℕ} (hr : 0 < r) (i : TowerGenerator) :
    rationalShift hr i.value = (i.rationalTranslate hr).value := Subtype.ext (i.rationalTranslate_value hr)
end OggCES.J0.CongruenceFourier
