module

public import OggCES.HahnTranslation

/-! The parabolic generator acts on the entire arithmetic congruence
Fourier tower. At every width its action is induced by actual translation
on the upper half-plane. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function Filter PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceSubgroup
open scoped Topology MatrixGroups

def rotate (u : ℂˣ) : Laurent ≃+* Laurent :=
  IsFractionRing.ringEquivOfRingEquiv (Reciprocity.translateSeries u)

@[simp] theorem rotate_series (u : ℂˣ) (S : PowerSeries ℂ) :
    rotate u (algebraMap _ Laurent S) = algebraMap _ Laurent (rescale u.val S) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

def unitAt {w : ℕ} (hw : 0 < w) (a : ℤ) : ℂˣ :=
  (Units.mk0 (RationalTranslation.phase w) ((RationalTranslation.phase_primitive hw).ne_zero hw.ne'))^a

theorem phase_character {w : ℕ} (hw : 0 < w) (a : ℤ) (n : ℕ) :
    ((translationCharacter^a) (Multiplicative.ofAdd ((n:ℚ)/w)):ℂ) = (unitAt hw a:ℂ)^n := by
  rw [MonoidHom.zpow_apply,Units.val_zpow_eq_zpow_val,char_at_width,unitAt,Units.val_zpow_eq_zpow_val,Units.val_mk0]
  rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]

theorem series_rotated {w : ℕ} (hw : 0 < w) (a : ℤ) (S : PowerSeries ℂ) :
    twistEquiv (translationCharacter^a) (seriesAt hw S) = seriesAt hw (rescale (unitAt hw a:ℂ) S) := by
  ext q
  change ((translationCharacter^a) (Multiplicative.ofAdd q):ℂ)*(seriesAt hw S).coeff q = _
  by_cases h : ∃ n : ℕ, (n:ℚ)/w=q
  · obtain ⟨n,rfl⟩ := h
    rw [phase_character,series_coeff,series_coeff,coeff_rescale]
  · have no : ∀ n : ℕ, (n:ℚ)/w ≠ q := by simpa using h
    rw [series_coeff_zero hw _ _ no,series_coeff_zero hw _ _ no,mul_zero]

theorem embed_rotate {w : ℕ} (hw : 0 < w) (a : ℤ) (x : Laurent) :
    twistEquiv (translationCharacter^a) (embedAt hw x) = embedAt hw (rotate (unitAt hw a) x) := by
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) x
  simp only [map_div₀,rotate_series,embed_series,series_rotated]

theorem congruence_slash {f : ℍ → ℂ} (sf : IsCongruenceMeromorphicFunction f) (g : SL(2,ℤ)) :
    IsCongruenceMeromorphicFunction (f ∣[(0:ℤ)] g) := by
  obtain ⟨⟨n,hn,inv⟩,mer,cusps⟩ := sf
  refine ⟨⟨n,hn,fun h hh ↦ ?_⟩,fun z ↦ ?_,fun h ↦ ?_⟩
  · have mem := (Gamma_normal n).conj_mem h hh g
    have e := congrArg (fun F : ℍ → ℂ ↦ F ∣[(0:ℤ)] g) (inv _ mem)
    simpa only [← SlashAction.slash_mul, mul_assoc, inv_mul_cancel, mul_one] using e
  · have hm : MeromorphicAt (f ∘ ofComplex) (meromorphicRootMobius g z) := by
      simpa only [meromorphicRootMobius,ofComplex_apply] using mer (g • z)
    have h := hm.comp_analyticAt (meromorphicRootMobius_analytic g z)
    apply h.congr
    filter_upwards with q
    simp [SL_slash_apply,meromorphicRootMobius]
  · simpa only [← SlashAction.slash_mul] using cusps (g*h)

private theorem param_translate {w : ℕ} (hw : 0 < w) (a : ℤ) (z : ℍ) :
    Periodic.qParam w ((ModularGroup.T^a • z : ℍ):ℂ) = (unitAt hw a:ℂ)*Periodic.qParam w z := by
  simp only [modular_T_zpow_smul,coe_vadd,Periodic.qParam,Complex.ofReal_natCast,Complex.ofReal_intCast,
    unitAt,Units.val_zpow_eq_zpow_val,Units.val_mk0,RationalTranslation.phase,Complex.ofReal_one,Complex.ofReal_inv,div_one,
    ← Complex.exp_intCast_mul,← Complex.exp_add]
  congr 1
  ring

theorem Represents.integral_translate {w : ℕ} (hw : 0 < w) (a : ℤ) {f : ℍ → ℂ} {x : Laurent}
    (rep : Represents w f x) : Represents w (f ∣[(0:ℤ)] (ModularGroup.T^a)) (rotate (unitAt hw a) x) := by
  obtain ⟨Y,U,t,c,hY,hU,U₀,vY,alg,rfl⟩ := rep
  let u := unitAt hw a
  have nz : (u:ℂ) ≠ 0 := u.ne_zero
  have algPhase : IsAlgebraic ℚ (RationalTranslation.phase w) :=
    IsAlgebraic.of_pow hw (by rw [(RationalTranslation.phase_primitive hw).pow_eq_one]; exact isAlgebraic_one)
  have au : IsAlgebraic ℚ (u:ℂ) := by
    change IsAlgebraic ℚ (((Units.mk0 _ _)^a : ℂˣ):ℂ)
    rw [Units.val_zpow_eq_zpow_val,Units.val_mk0]
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).toSubfield.zpow_mem (mem_algebraicClosure_iff.mpr algPhase) a)
  have hV : AnalyticAt ℂ (fun q : ℂ ↦ U (u*q)) 0 :=
    hU.comp_of_eq (f := fun q : ℂ ↦ u*q) (analyticAt_const.mul analyticAt_id) (mul_zero _)
  have ts := PadicDisc.taylor_at_phase hU nz
  refine ⟨fun q ↦ Y (u*q),fun q ↦ U (u*q),t,(u:ℂ)^t*c,fun z ↦ ?_,hV,by simpa using U₀,?_,?_,?_⟩
  · simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one,hY,param_translate hw]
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

theorem atLevel_translate {w : ℕ} (hw : 0 < w) (a : ℤ) {x : PuiseuxAmbient} (hx : x ∈ atLevel hw) :
    twistEquiv (translationCharacter^a) x ∈ atLevel hw := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [embed_rotate]
  refine ⟨_,?_,rfl⟩
  have inc : fieldAtWidth w ≤ (fieldAtWidth w).comap (rotate (unitAt hw a)).toRingHom := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨f,sf,rep⟩
    exact Subfield.subset_closure ⟨_,congruence_slash sf _,rep.integral_translate hw a⟩
  exact inc hy

theorem tower_translate (a : ℤ) {x : PuiseuxAmbient} (hx : x ∈ tower) :
    twistEquiv (translationCharacter^a) x ∈ tower := by
  obtain ⟨w,hw⟩ := mem_tower.mp hx
  exact mem_tower.mpr ⟨w,atLevel_translate _ a hw⟩

end OggCES.J0.CongruenceFourier
