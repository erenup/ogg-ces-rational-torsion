import OggCES.ComplexCuspSpecialization
import OggCES.ReciprocalNormDegree
import OggCES.UniformizerBranchRigidity

/-! The DVR at a complex cusp and common local analytic parameters at the same center. -/

section
noncomputable section
namespace OggCES.J0.ComplexCusp
open Function Filter DiscCenter NormalizedCharts GlobalTate IsDedekindDomain WithZero ReciprocalNormDegree
open scoped Topology MatrixGroups
variable {N : ℕ} (hn : 0<N)
local notation "FF" => field ℂ N hn.ne'
local notation "RR" => reciprocalChart ℂ N hn.ne'
local notation "jcoord" => NormalizedCharts.parameter ℂ N hn.ne'
local instance cuspCenterCommRing (n : ℕ) (nz : n≠0) : CommRing (reciprocalChart ℂ n nz) :=
  (reciprocalChart ℂ n nz).toCommRing
local instance cuspCenterAlgebra (n : ℕ) (nz : n≠0) : Algebra (reciprocalChart ℂ n nz) (field ℂ n nz) :=
  inverseToField ℂ n nz
local instance cuspCenterFraction (n : ℕ) (nz : n≠0) : IsFractionRing (reciprocalChart ℂ n nz) (field ℂ n nz) :=
  invFraction ℂ n nz
local instance cuspCenterDedekind (n : ℕ) (nz : n≠0) : IsDedekindDomain (reciprocalChart ℂ n nz) := invDedekind ℂ n nz

theorem specialization_zero (g : SL(2,ℤ)) (a : RR) : specialization hn g a=0 ↔ cuspVal hn g a.val<1 := by
  have lim : (branch hn g a.val).val.Tendsto (𝓝 (specialization hn g a)) := residueValue_spec _ _
  change _ ↔ germValuation (0:ℂ) (branch hn g a.val) < 1
  rw [small_iff_tendsto]
  exact ⟨fun e ↦ by simpa only [← e] using lim,fun h ↦ TatePoint.unique_limit _ lim h⟩

theorem center (g : SL(2,ℤ)) : ∃ p : HeightOneSpectrum RR,
    p.asIdeal = RingHom.ker (specialization hn g).toRingHom ∧ (cuspVal hn g).IsEquiv (p.valuation FF) := by
  let a := normalizedCoordinate ℂ jcoord⁻¹
  have na : a≠0 := fun h ↦ (inv_ne_zero (parameter_ne_zero ℂ N hn.ne')) (congrArg Subtype.val h)
  obtain ⟨p,eqv,mem⟩ := OpenPlaceSeparation.exists_center_of_small (R:=↑RR) (K:=↑FF) (t:=a)
    (cuspVal hn g) (reciprocal_bounded hn g) na (inverse_coordinate_small hn g)
  exact ⟨p,Ideal.ext fun t ↦ (mem t).trans (specialization_zero hn g t).symm,eqv⟩

private theorem pull_bounded (p : Param (0:ℂ)) {x : germs (0:ℂ)} (h : germValuation (0:ℂ) x ≤ 1) :
    germValuation (0:ℂ) (p.pull x) ≤ 1 := by
  obtain ⟨c,lim⟩ := TatePoint.exists_limit x h
  have l := p.limit x lim
  generalize p.pull x = y at l ⊢
  obtain ⟨_,F,m,rfl⟩ := y
  have ord := (tendsto_nhds_iff_meromorphicOrderAt_nonneg m).mp ⟨c,Germ.coe_tendsto.mp l⟩
  exact (expNegOrder_anti ord).trans_eq rfl

private theorem common_at {R₁ K₁ : Type*} [CommRing R₁] [IsDedekindDomain R₁]
    [Algebra ℂ R₁] [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    (p : HeightOneSpectrum R₁) (s : R₁ →ₐ[ℂ] ℂ) (ker : p.asIdeal = RingHom.ker s.toRingHom)
    (f g : K₁ →+* germs (0:ℂ))
    (hf : ((germValuation (0:ℂ)).comap f).IsEquiv (p.valuation K₁))
    (hg : ((germValuation (0:ℂ)).comap g).IsEquiv (p.valuation K₁))
    (constants : ∀ (P Q : Param (0:ℂ)) (c : ℂ),
      P.pull (f (algebraMap R₁ K₁ (algebraMap ℂ R₁ c))) =
      Q.pull (g (algebraMap R₁ K₁ (algebraMap ℂ R₁ c)))) :
    ∃ P Q : Param (0:ℂ), P.pull.comp f = Q.pull.comp g := by
  obtain ⟨π,hπ⟩ := p.valuation_exists_uniformizer K₁
  have ne : π ≠ 0 := fun e ↦ exp_ne_zero (hπ.symm.trans (e ▸ map_zero _))
  have small : p.valuation K₁ π < 1 := by rw [hπ,← exp_zero]; exact exp_lt_exp.mpr (by decide)
  obtain ⟨P,Q,m,tiny⟩ := parameter_pair ((map_ne_zero f).mpr ne) ((map_ne_zero g).mpr ne)
    (hf.lt_one_iff_lt_one.mpr small) (hg.lt_one_iff_lt_one.mpr small)
  refine ⟨P,Q,NormalizedBranch.rigid p s ker (P.pull.comp f) (Q.pull.comp g)
    (germValuation (0:ℂ)) π hπ m tiny ?_ (constants P Q)⟩
  intro x hx
  exact ⟨pull_bounded P (hf.le_one_iff_le_one.mpr hx),pull_bounded Q (hg.le_one_iff_le_one.mpr hx)⟩

private theorem pull_constants (P Q : Param (0:ℂ)) (g h : SL(2,ℤ)) (c : ℂ) :
    P.pull (branch hn g (algebraMap ℂ FF c)) = Q.pull (branch hn h (algebraMap ℂ FF c)) := by
  apply Subtype.ext
  change (branch hn g (algebraMap ℂ FF c)).val.compTendsto P.chart P.punctured =
    (branch hn h (algebraMap ℂ FF c)).val.compTendsto Q.chart Q.punctured
  rw [branch_constants,branch_constants]
  rfl

theorem common_parameters {g h : SL(2,ℤ)} (eqn : specialization hn g=specialization hn h) :
    ∃ P Q : Param (0:ℂ), P.pull.comp (branch hn g) = Q.pull.comp (branch hn h) := by
  obtain ⟨p,ker,hg⟩ := center hn g
  obtain ⟨q,ker',hh⟩ := center hn h
  rw [← eqn] at ker'
  obtain rfl : p = q := HeightOneSpectrum.ext (ker.trans ker'.symm)
  exact common_at p (specialization hn g) ker (branch hn g) (branch hn h) hg hh
    (fun P Q c ↦ pull_constants hn P Q g h c)

end OggCES.J0.ComplexCusp
