import OggCES.ArithmeticSlashOrbit
import OggCES.TowerAnalyticRepresentatives
import OggCES.CDTWohlfahrtCriterion

/-! Recognition of weakly holomorphic functions in the arithmetic congruence
Fourier tower. A series in the tower with a holomorphic representative away
from the cusps already has a finite principal symmetry group. -/

section
noncomputable section
namespace OggCES.CDT
open Matrix OggCES.J0 UpperHalfPlane ModularForm Function Filter TraceCongruence CongruenceFourier
  AnalyticPoles LaurentEvaluation PowerSeries CongruenceSubgroup
open scoped Topology MatrixGroups Manifold

theorem expansion_enlarge {w r : ℕ} (hw : 0 < w) (hr : 0 < r)
    {S : PowerSeries ℂ} {f : ℍ → ℂ} (ex : Expansion w (fun i ↦ S.coeff i) f) :
    Expansion (w*r) (fun i ↦ (expand r hr.ne' S).coeff i) f := by
  intro z
  have ep : Periodic.qParam (w*r : ℕ) (z:ℂ)^r = Periodic.qParam w z := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
    congr 1
    have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have wn : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp
  let inj : Injective (r*·) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left hr e
  apply (inj.hasSum_iff (fun m hm ↦ ?_)).mp
  · change HasSum (fun n ↦ (expand r hr.ne' S).coeff (r*n) * Periodic.qParam (w*r : ℕ) z^(r*n)) _
    simpa only [coeff_expand_mul,pow_mul,ep] using ex z
  · change (expand r hr.ne' S).coeff m * _ = 0
    rw [coeff_expand_of_not_dvd _ _ _ (fun ⟨n,e⟩ ↦ hm ⟨n,e.symm⟩),zero_mul]

private theorem analytic_hol {f : ℍ → ℂ} (hol : MDiff f) (z : ℍ) : AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem all_orders_of_high {f : ℍ → ℂ} (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    (high : ∀ᶠ z in atImInfty, f z = 0) : ∀ z, order f z = ⊤ := by
  obtain ⟨y,above⟩ := (atImInfty_mem _).mp high
  let z : ℍ := ⟨⟨0,max y 0+1⟩, by dsimp; positivity⟩
  have abovez : y < (z:ℂ).im := lt_of_le_of_lt (le_max_left y 0) (lt_add_one _)
  have van : order f z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds abovez)] with q pos big
    apply above (ofComplex q)
    rw [ofComplex_apply_of_im_pos pos]
    exact (show y ≤ q.im from big.le)
  have mh : MeromorphicOn (f ∘ ofComplex) {v : ℂ | 0 < v.im} := fun v hv ↦ mer ⟨v,hv⟩
  intro t
  by_contra ht
  exact (mh.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_im_gt 0).isPreconnected t.im_pos z.im_pos ht) van

theorem congruence_of_fourier_mem_tower {h : ℕ} (hp : 0 < h)
    (S : PowerSeries ℂ) {f : ℍ → ℂ} (hol : MDiff f) (ex : Expansion h (fun i ↦ S.coeff i) f)
    (mem : seriesAt hp S ∈ tower) : f ∈ congruence 0 := by
  let v : tower := ⟨_,mem⟩
  obtain ⟨i,ei⟩ := TowerGenerator.value_surjective v
  let r : ℕ := i.width
  have rp : 0 < r := i.width.property
  let W := h*r
  have wr : 0 < W := Nat.mul_pos hp rp
  obtain ⟨a,rep,ea⟩ := i.at_divisible_width wr (dvd_mul_left r h)
  let A := expand r rp.ne' S
  have emb : embedAt wr a = embedAt wr (algebraMap (PowerSeries ℂ) Laurent A) := by
    rw [ea,ei]
    change seriesAt hp S = embedAt wr (algebraMap (PowerSeries ℂ) Laurent A)
    rw [← change_series r rp]
    exact (embed_series hp S).symm.trans (embed_change hp rp _).symm
  have la : classicalLaurent a = (A : LaurentSeries ℂ) :=
    (congrArg classicalLaurent ((embedAt wr).injective emb)).trans (classicalLaurent_series A)
  obtain ⟨Y,_,val,eval⟩ := rep.evaluates
  have high : ∀ᶠ z in atImInfty, f z-i.f z=0 := by
    have tq := (Periodic.qParam_tendsto (show 0 < (W:ℝ) by exact_mod_cast wr)).comp tendsto_coe_atImInfty
    filter_upwards [tq.eventually eval] with z ez
    rw [la] at ez
    have hz := expansion_enlarge hp rp ex z
    have ef : Evaluates (A : LaurentSeries ℂ) (Periodic.qParam W z) (f z) := by
      simpa only [A,W,PadicDisc.pack,HahnSeries.single_zero_one,one_mul,zpow_zero] using
        (PadicDisc.pack_eval (b := (0:ℤ)) (Periodic.qParam_ne_zero _) hz)
    exact sub_eq_zero.mpr ((ef.unique ez).trans (val z).symm)
  have all := all_orders_of_high (f := f-i.f)
    (fun z ↦ ((analytic_hol hol z).meromorphicAt.sub (i.modular.2.1 z))) high
  obtain ⟨m,hm,fix⟩ := i.modular.1
  refine ⟨m,hm,fun g hg ↦ ?_⟩
  have sub_slash : (f - i.f) ∣[(0 : ℤ)] g = (f ∣[(0 : ℤ)] g) - (i.f ∣[(0 : ℤ)] g) := by
    ext z
    simp [SL_slash_apply]
  have isl : (f-i.f) ∣[(0:ℤ)] g = (f ∣[(0:ℤ)] g)-i.f := by rw [sub_slash, fix g hg]
  funext z
  have e := (slash_order (f-i.f) g z).trans (all (g • z))
  rw [isl] at e
  have localEq := meromorphicOrderAt_eq_top_iff.mp e
  have same := meromorphicOrderAt_eq_top_iff.mp (all z)
  have loc : ((f ∣[(0:ℤ)] g) ∘ ofComplex) =ᶠ[𝓝[≠] (z:ℂ)] f ∘ ofComplex := by
    filter_upwards [localEq,same] with q eq₁ eq₂
    exact (sub_eq_zero.mp eq₁).trans (sub_eq_zero.mp eq₂).symm
  have hol' : MDiff (f ∣[(0:ℤ)] g) := by
    have eqf : (f ∣[(0:ℤ)] g) = fun z : ℍ ↦ f (g • z) := by funext t; simp [SL_slash_apply]
    rw [eqf]
    exact hol.comp (mdifferentiable_smul (g := g) (by change 0 < ((SpecialLinearGroup.mapGL ℝ g).det:ℝ); simp))
  simpa only [Function.comp_apply,ofComplex_apply] using tendsto_nhds_unique_of_eventuallyEq
    (analytic_hol hol' z).continuousAt.continuousWithinAt (analytic_hol hol z).continuousAt.continuousWithinAt loc

end OggCES.CDT
