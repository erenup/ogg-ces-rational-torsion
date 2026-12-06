module

public import OggCES.CongruenceFourierField
public import OggCES.CuspBranchAtWidth

/-! Arithmetic congruence Fourier fields in one ambient field of rational
exponents. Changing the width preserves both the analytic function and its
element of the union. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function Filter PowerSeries UpperHalfPlane TraceCongruence
open scoped Topology

abbrev PuiseuxAmbient := HahnSeries ℚ ℂ

def exponent (w : ℕ) : ℕ →+ ℚ where
  toFun n := n / (w : ℚ)
  map_zero' := zero_div _
  map_add' a b := by simp [add_div]

theorem exponent_order {w : ℕ} (hw : 0 < w) (a b : ℕ) :
    exponent w a ≤ exponent w b ↔ a ≤ b := by
  change (a:ℚ) / w ≤ b / w ↔ _
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast hw)]
  exact_mod_cast Iff.rfl

def seriesAt {w : ℕ} (hw : 0 < w) : PowerSeries ℂ →+* PuiseuxAmbient :=
  (HahnSeries.embDomainRingHom (exponent w)
    (fun a b e ↦ Nat.le_antisymm ((exponent_order hw a b).mp e.le) ((exponent_order hw b a).mp e.ge))
    (exponent_order hw)).comp HahnSeries.toPowerSeries.symm.toRingHom

theorem series_coeff {w : ℕ} (hw : 0 < w) (S : PowerSeries ℂ) (n : ℕ) :
    (seriesAt hw S).coeff (n / (w:ℚ)) = S.coeff n := by
  change (HahnSeries.embDomain _ _).coeff (exponent w n) = _
  exact HahnSeries.embDomain_mk_coeff (f := (exponent w : ℕ → ℚ)) _ (exponent_order hw) (x := HahnSeries.toPowerSeries.symm S) (a := n)

theorem series_coeff_zero {w : ℕ} (hw : 0 < w) (S : PowerSeries ℂ) (a : ℚ)
    (no : ∀ n : ℕ, (n:ℚ)/w ≠ a) : (seriesAt hw S).coeff a = 0 :=
  HahnSeries.embDomain_of_notMem_range (by rintro ⟨n,hn⟩; exact no n hn)

theorem series_injective {w : ℕ} (hw : 0 < w) : Injective (seriesAt hw) := by
  intro S T e
  ext n
  simpa only [series_coeff] using congrArg (fun s : PuiseuxAmbient ↦ s.coeff ((n:ℚ)/w)) e

/-- Sends the local parameter q_w to the monomial of exponent 1/w. -/
def embedAt {w : ℕ} (hw : 0 < w) : Laurent →+* PuiseuxAmbient :=
  IsFractionRing.lift (series_injective hw)

def changeWidth (r : ℕ) (hr : 0 < r) : Laurent →+* Laurent :=
  IsFractionRing.lift (g := (algebraMap (PowerSeries ℂ) Laurent).comp (expand r hr.ne').toRingHom)
    ((IsFractionRing.injective (PowerSeries ℂ) Laurent).comp (Weierstrass.inj_expand r hr.ne'))

@[simp] theorem change_series (r : ℕ) (hr : 0 < r) (S : PowerSeries ℂ) :
    changeWidth r hr (algebraMap (PowerSeries ℂ) Laurent S) = algebraMap _ _ (expand r hr.ne' S) :=
  IsFractionRing.lift_algebraMap _ _

private theorem series_change {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (S : PowerSeries ℂ) :
    seriesAt (Nat.mul_pos hw hr) (expand r hr.ne' S) = seriesAt hw S := by
  ext a
  have rel (n : ℕ) : (((r*n:ℕ):ℚ) / (w*r:ℕ)) = (n:ℚ)/w := by
    push_cast
    field_simp
  by_cases h : ∃ n : ℕ, (n:ℚ)/w = a
  · obtain ⟨n,rfl⟩ := h
    rw [← rel n,series_coeff,coeff_expand_mul,rel n,series_coeff]
  · rw [series_coeff_zero hw S a (by simpa using h)]
    by_cases larger : ∃ m : ℕ, (m:ℚ)/(w*r:ℕ) = a
    · obtain ⟨m,rfl⟩ := larger
      rw [series_coeff]
      apply coeff_expand_of_not_dvd
      rintro ⟨n,rfl⟩
      exact h ⟨n,(rel n).symm⟩
    · exact series_coeff_zero _ _ a (by simpa using larger)

@[simp] theorem embed_series {w : ℕ} (hw : 0 < w) (S : PowerSeries ℂ) :
    embedAt hw (algebraMap (PowerSeries ℂ) Laurent S) = seriesAt hw S := IsFractionRing.lift_algebraMap _ _

/-- Replacing the cusp parameter by an r-th root has no effect in the
field of rational-exponent Laurent expansions. -/
theorem embed_change {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (x : Laurent) :
    embedAt (Nat.mul_pos hw hr) (changeWidth r hr x) = embedAt hw x := by
  have reg (S : PowerSeries ℂ) : embedAt (Nat.mul_pos hw hr) (changeWidth r hr (algebraMap _ Laurent S)) =
        embedAt hw (algebraMap _ Laurent S) := by
    rw [change_series]
    simpa only [embed_series] using series_change hw hr S
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) x
  simp only [map_div₀,reg]

private theorem param_change {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (z : ℍ) :
    Periodic.qParam (w*r:ℕ) (z:ℂ)^r = Periodic.qParam w z := by
  simp only [Periodic.qParam,← Complex.exp_natCast_mul,Complex.ofReal_natCast]
  congr 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hw.ne', Nat.cast_ne_zero.mpr hr.ne']

private theorem power_punctured {r : ℕ} (hr : 0 < r) :
    Tendsto (fun q : ℂ ↦ q^r) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · conv_rhs => rw [← zero_pow hr.ne' (M₀ := ℂ)]
    exact (continuousAt_id.pow r).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with q h
    exact pow_ne_zero _ h

theorem Represents.change_width {w r : ℕ} (hw : 0 < w) (hr : 0 < r) {f : ℍ → ℂ} {x : Laurent}
    (rep : Represents w f x) : Represents (w*r) f (changeWidth r hr x) := by
  obtain ⟨Y,U,t,c,atCusp,hol,U₀,values,alg,rfl⟩ := rep
  let V := fun q : ℂ ↦ U (q^r)
  have v : AnalyticAt ℂ V 0 := hol.comp_of_eq (f := fun q : ℂ ↦ q^r) (analyticAt_id.pow r) (zero_pow hr.ne')
  have tv := PadicDisc.taylor_at_power hol hr.ne'
  refine ⟨fun q ↦ Y (q^r), V, (r:ℤ)*t, c,fun z ↦ (atCusp z).trans (congrArg Y (param_change hw hr z).symm),
    v,by simp [V,hr.ne',U₀],?_,?_,?_⟩
  · filter_upwards [(power_punctured hr).eventually values] with q e
    simpa only [V,← zpow_natCast q,← zpow_mul] using e
  · intro i
    change IsAlgebraic ℚ (c*(taylorAtZero (fun q : ℂ ↦ U (q^r))).coeff i)
    rw [tv]
    by_cases h : r ∣ i
    · obtain ⟨j,rfl⟩ := h
      simpa only [coeff_expand_mul] using alg j
    · rw [coeff_expand_of_not_dvd _ _ _ h,mul_zero]
      exact isAlgebraic_zero
  · simp only [laurent,map_mul,map_zpow₀,change_series,expand_X,expand_C,map_pow]
    rw [← zpow_natCast,← zpow_mul]
    rw [show taylorAtZero V = _ from tv]


theorem change_mem {w r : ℕ} (hw : 0 < w) (hr : 0 < r) {x : Laurent} (hx : x ∈ fieldAtWidth w) :
    changeWidth r hr x ∈ fieldAtWidth (w*r) := by
  have sub : fieldAtWidth w ≤ (fieldAtWidth (w*r)).comap (changeWidth r hr) := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨f,modular,rep⟩
    exact Subfield.subset_closure ⟨f,modular,rep.change_width hw hr⟩
  exact sub hx

/-- The actual arithmetic field at width w inside one common Hahn field. -/
def atLevel {w : ℕ} (hw : 0 < w) : Subfield PuiseuxAmbient := (fieldAtWidth w).map (embedAt hw)

theorem level_le {w v : ℕ} (hw : 0 < w) (hv : 0 < v) (h : w ∣ v) : atLevel hw ≤ atLevel hv := by
  obtain ⟨r,rfl⟩ := h
  have hr : 0 < r := Nat.pos_of_mul_pos_left hv
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨_,change_mem hw hr ha,embed_change hw hr a⟩

/-- The union over all cusp widths, with its actual subfield structure. -/
def tower : Subfield PuiseuxAmbient := ⨆ w : ℕ+, atLevel w.property

theorem mem_tower {x : PuiseuxAmbient} : x ∈ tower ↔ ∃ w : ℕ+, x ∈ atLevel w.property := by
  apply Subfield.mem_iSup_of_directed
  intro a b
  refine ⟨a*b,level_le a.property (a*b).property ?_,level_le b.property (a*b).property ?_⟩
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

end OggCES.J0.CongruenceFourier
