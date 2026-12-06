module
public import OggCES.CDTWeakDiskLift
public import OggCES.CDTWeakFieldHolonomy

/-! Exact Fourier series of the analytically continued weak orbit branch,
including a negative initial exponent and a nonminimal Fourier width. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CDTLambdaCoordinate J0.TraceCongruence J0.CongruenceFourier Metric
  UpperHalfPlane ModularForm Filter Function PowerSeries
open scoped MatrixGroups Topology Manifold

theorem signed_monomial {L : Type*} [Field L] {q : L} (nq : q≠0)
    {e N l c : ℕ} {b : ℤ} (shift : (e:ℤ)=(N:ℤ)*l+c*b) :
    q^e = (q^N)^l*(q^c)^b := by
  rw [← zpow_natCast,shift,zpow_add₀ nq,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast]

private theorem disk_germ {h : ℕ} {f : ℍ → ℂ} {S : PowerSeries ℂ}
    (sums : ∀ z : ℍ, HasSum (fun i ↦ S.coeff i * Periodic.qParam h z^i) (f z)) :
    AnalyticAt ℂ (ArchConvergence.diskSum S) 0 ∧ taylorAtZero (ArchConvergence.diskSum S) = S := by
  let z₀ : ℍ := ⟨Complex.I, by simp⟩
  let q := Periodic.qParam h z₀
  have conv : ArchConvergence.Converges S := by
    refine ⟨‖q‖,norm_pos_iff.mpr (Periodic.qParam_ne_zero _),?_⟩
    let _ : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
    change Summable (fun n ↦ ‖S.coeff n‖ * ‖q‖^n)
    simpa [q] using (sums z₀).summable.norm
  obtain ⟨s,hs,an,vals⟩ := ArchConvergence.analytic_sum conv
  have at0 := an 0 (mem_ball_self hs)
  refine ⟨at0,PadicDisc.taylor_of_eventual_sum at0 S ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hs)] with q hq
  exact vals q (mem_ball_zero_iff.mp hq)

def expandedUnit {N : ℕ} (hn : 0<N) : PowerSeries ℤ :=
  expand N hn.ne' (EulerRoot.product fun i ↦ etaExponent 4 exponents (i+1))

theorem cleared_fourier_series {Γ : Subgroup SL(2,ℤ)} {N h c : ℕ} (hn : 0<N) (hh : 0<h) (hc : 0<c)
    (level : 2*N=h*c) (width : cuspWidth Γ ∣ 2*N) {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g=f) {S : PowerSeries ℤ} {b : ℤ} (d₀ d : ℕ+)
    (sums : ∀ z : ℍ, HasSum (fun i ↦ (S.coeff i : ℂ)*Periodic.qParam h z^i)
      ((d₀:ℕ)*Periodic.qParam h z^(-b)*f z)) {e l : ℕ}
    (shift : (e:ℤ)=(N:ℤ)*l+c*b)
    (a : AnalyticAt ℂ (clearedCusp N l f (QuotientGroup.mk (1:SL(2,ℤ)) : SL(2,ℤ) ⧸ Γ)) 0) :
    taylorAtZero (fun q ↦ ((d:ℕ):ℂ)*clearedCusp N l f (QuotientGroup.mk (1:SL(2,ℤ)) : SL(2,ℤ) ⧸ Γ) q) =
      C (((d:ℕ):ℂ)/(d₀:ℕ)) * (X^e * ((expandedUnit hn).map (Int.castRingHom ℂ))^l *
        (expand c hc.ne' (S.map (Int.castRingHom ℂ)))) := by
  let A := S.map (Int.castRingHom ℂ)
  let U := ArchConvergence.diskSum A
  have sums' (z : ℍ) : HasSum (fun i ↦ A.coeff i*Periodic.qParam h z^i)
      ((d₀:ℕ)*Periodic.qParam h z^(-b)*f z) := by simpa [A] using sums z
  obtain ⟨an,tay⟩ := disk_germ sums'
  let W (q : ℂ) := etaUnitAtZero 4 exponents (q^N)
  have aw : AnalyticAt ℂ W 0 := (show AnalyticAt ℂ (etaUnitAtZero 4 exponents) ((0:ℂ)^N) by
    rw [zero_pow hn.ne']; exact analyticAt_etaUnitAtZero ..).comp (f := fun q : ℂ ↦ q^N) (analyticAt_id.pow N)
  let D (q : ℂ) := U (q^c)
  have ad : AnalyticAt ℂ D 0 := (show AnalyticAt ℂ U ((0:ℂ)^c) by rw [zero_pow hc.ne']; exact an).comp
    (f := fun q : ℂ ↦ q^c) (analyticAt_id.pow c)
  let T : ℂ → ℂ := (fun _ ↦ ((d:ℕ):ℂ)/(d₀:ℕ)) * (id^e*W^l*D)
  have atT : AnalyticAt ℂ T 0 := analyticAt_const.mul (((analyticAt_id.pow e).mul (aw.pow l)).mul ad)
  let i₀ : SL(2,ℤ) ⧸ Γ := QuotientGroup.mk 1
  let G (q : ℂ) := ((d:ℕ):ℂ)*clearedCusp N l f i₀ q
  have atG : AnalyticAt ℂ G 0 := analyticAt_const.mul a
  have agree : G =ᶠ[𝓝[≠] 0] T := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) one_pos)] with q nq small
    have qn : q≠0 := nq
    obtain ⟨z,hz⟩ := exists_qParam_eq (Nat.mul_pos (by decide : 0<2) hn) (mem_ball_zero_iff.mp small) qn
    have eq₂ : Periodic.qParam 2 z=q^N := by
      simpa only [hz,Nat.cast_ofNat] using (qParam_power_at_width (a:=2) (by decide) hn z).symm
    have eqh : Periodic.qParam h z=q^c := by
      simpa only [← level,hz] using (qParam_power_at_width hh hc z).symm
    have orig : WeakOrbit.branch Γ f i₀ z = f z := by
      simpa only [i₀,inv_one,one_smul] using WeakOrbit.branch_mk inv (1:SL(2,ℤ)) z
    have ev : U (q^c) = (d₀:ℕ)*(q^c)^(-b)*f z := by simpa only [← eqh,U,ArchConvergence.diskSum] using (sums' z).tsum_eq
    have dc : ((d₀:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d₀.property.ne'
    change ((d:ℕ):ℂ)*clearedCusp N l f i₀ q =
      (((d:ℕ):ℂ)/(d₀:ℕ)) * (q^e* W q^l*U (q^c))
    rw [← hz,clearedCusp_at_qParam hn width inv,orig,hz,eq₂,ev,signed_monomial qn shift,
      coordinate,mul_pow,zpow_neg]
    dsimp only [W]
    field_simp [zpow_ne_zero b (pow_ne_zero c qn)]
  have all := (atG.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE atT.continuousAt).mp agree
  change taylorAtZero G = _
  rw [taylorAtZero_congr all]
  dsimp only [T]
  rw [taylorAtZero_mul analyticAt_const (((analyticAt_id.pow e).mul (aw.pow l)).mul ad),
    PadicDisc.taylor_const,taylorAtZero_mul ((analyticAt_id.pow e).mul (aw.pow l)) ad,
    taylorAtZero_mul (analyticAt_id.pow e) (aw.pow l),RootExpansion.taylorAtZero_pow analyticAt_id,
    PadicDisc.taylor_id,RootExpansion.taylorAtZero_pow aw]
  dsimp only [D,W]
  rw [PadicDisc.taylor_at_power (analyticAt_etaUnitAtZero ..) hn.ne',taylor_etaUnitAtZero_eq_eulerProduct,
    PadicDisc.taylor_at_power an hc.ne',tay,expandedUnit,map_expand]

local instance : CharZero PuiseuxAmbient :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective

theorem embedded_cleared_series {Γ : Subgroup SL(2,ℤ)} {N h c : ℕ} (hn : 0<N) (hh : 0<h) (hc : 0<c)
    (level : 2*N=h*c) (width : cuspWidth Γ ∣ 2*N) {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g=f) {S : PowerSeries ℤ} {b : ℤ} (d₀ d : ℕ+)
    (sums : ∀ z : ℍ, HasSum (fun i ↦ (S.coeff i : ℂ)*Periodic.qParam h z^i)
      ((d₀:ℕ)*Periodic.qParam h z^(-b)*f z)) {e l : ℕ}
    (shift : (e:ℤ)=(N:ℤ)*l+c*b)
    (a : AnalyticAt ℂ (clearedCusp N l f (QuotientGroup.mk (1:SL(2,ℤ)) : SL(2,ℤ) ⧸ Γ)) 0) :
    seriesAt (Nat.mul_pos (by decide : 0<2) hn) (taylorAtZero (fun q ↦ ((d:ℕ):ℂ)*
      clearedCusp N l f (QuotientGroup.mk (1:SL(2,ℤ)) : SL(2,ℤ) ⧸ Γ) q)) =
      (d:ℕ)*coordinateValue^l*((seriesAt hh X)^b*seriesAt hh (S.map (Int.castRingHom ℂ))/(d₀:ℕ)) := by
  rw [cleared_fourier_series hn hh hc level width inv d₀ d sums shift a]
  let pos := Nat.mul_pos (by decide : 0<2) hn
  let φ := seriesAt pos
  let q := φ X
  have nq : q≠0 := (map_ne_zero_iff _ (series_injective pos)).mpr X_ne_zero
  have xp : seriesAt hh X=q^c := by
    have ex := embed_expand hh hc pos level (X : PowerSeries ℤ)
    rw [expand_X,map_pow] at ex
    simpa only [seriesEmbedding,RingHom.comp_apply,map_X,φ,q] using ex.symm
  have up : coordinateValue = q^N * φ ((expandedUnit hn).map (Int.castRingHom ℂ)) := by
    rw [← coordinate_at_width hn,forward,map_mul,expand_X,map_mul,map_pow]
    simp only [seriesEmbedding,RingHom.comp_apply,map_X,expandedUnit,φ,q]
  have sp : φ (expand c hc.ne' (S.map (Int.castRingHom ℂ))) = seriesAt hh (S.map (Int.castRingHom ℂ)) := by
    simpa only [seriesEmbedding,RingHom.comp_apply,map_expand,φ] using embed_expand hh hc pos level S
  have scal : φ (C (((d:ℕ):ℂ)/(d₀:ℕ))) = ((d:ℕ):PuiseuxAmbient)/(d₀:ℕ) := by
    change (φ.comp C) _ = _
    rw [map_div₀,map_natCast,map_natCast]
  change φ _ = _
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,scal,sp,xp,up,mul_pow]
  change _ * (q^e * _ * _) = _
  rw [signed_monomial nq shift]
  ring

end OggCES.CDT.WeakFields
