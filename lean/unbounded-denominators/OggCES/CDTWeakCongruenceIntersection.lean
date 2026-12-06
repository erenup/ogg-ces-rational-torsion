module
public import OggCES.CDTCommonWidthField
public import OggCES.CDTClearedFourier
public import OggCES.CDTWeakConstantDescent

/-! A bounded weak modular field meets the full arithmetic congruence tower
only in the prescribed principal level, by its actual cusp widths. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 CongruenceFourier UpperHalfPlane Function Filter ModularForm CongruenceSubgroup
  TraceCongruence LaurentEvaluation AnalyticPoles Matrix ModularGroup CDTLambdaCoordinate PowerSeries
open scoped MatrixGroups Topology Manifold

set_option backward.isDefEq.respectTransparency false in
theorem bounded_generator_width (n : ℕ) {x : PuiseuxAmbient} (hx : x ∈ boundedGenerators n) :
    x ∈ widthField n := by
  obtain ⟨Γ,_,wid,w,wp,f,good,h,d,b,A,_,sums,rfl⟩ := hx
  refine ⟨h*⟨w 1,wp 1⟩,fun W hW dv ↦ ?_⟩
  have dh : (h:ℕ) ∣ W := (dvd_mul_right (h:ℕ) (w 1)).trans dv
  have dm : w 1 ∣ W := (dvd_mul_left (w 1) (h:ℕ)).trans dv
  obtain ⟨r,rfl⟩ := dh
  have hr : 0<r := Nat.pos_of_mul_pos_left hW
  have mer : MeromorphicInParameter (w 1) f := by simpa using good.2.2 1
  obtain ⟨Y,ym,val⟩ := mer.of_dvd hW dm
  let S := A.map (Int.castRingHom ℂ)
  let B := expand r hr.ne' S
  let a := laurent ((r:ℤ)*b) 1 B
  let L : LaurentSeries ℂ := HahnSeries.C (((d:ℕ):ℂ)⁻¹)*classicalLaurent a
  have sum : Expansion h (fun k ↦ S.coeff k)
      (fun z : ℍ ↦ ((d:ℕ):ℂ)*Periodic.qParam (h:ℕ) z^(-b)*f z) := by
    intro z; simpa only [S,coeff_map,Int.coe_castRingHom] using sums z
  have all (z : ℍ) : Evaluates L (Periodic.qParam ((h:ℕ)*r:ℕ) z) (f z) := by
    let q := Periodic.qParam ((h:ℕ)*r:ℕ) z
    have nq : q≠0 := Periodic.qParam_ne_zero _
    have wh : q^r = Periodic.qParam (h:ℕ) z := qParam_power_at_width h.property hr z
    have s := expansion_enlarge h.property hr sum z
    have u : Evaluates (classicalLaurent a) q
        (q^((r:ℤ)*b)*(((d:ℕ):ℂ)*Periodic.qParam (h:ℕ) z^(-b)*f z)) := by
      rw [show classicalLaurent a=PadicDisc.pack ((r:ℤ)*b) (C 1*B) from classicalLaurent_germ ..,map_one,one_mul]
      exact PadicDisc.pack_eval nq s
    have dv : ((d:ℕ):ℂ)≠0 := by exact_mod_cast d.property.ne'
    have eqn : (((d:ℕ):ℂ)⁻¹)*(q^((r:ℤ)*b)*(((d:ℕ):ℂ)*Periodic.qParam (h:ℕ) z^(-b)*f z))=f z := by
      rw [_root_.zpow_mul,zpow_natCast,wh,_root_.zpow_neg]
      field_simp [dv,Periodic.qParam_ne_zero]
    exact eqn ▸ (eval_C (((d:ℕ):ℂ)⁻¹) q).mul nq u
  refine ⟨f,Y,L,fun z ↦ ((UpperHalfPlane.mdifferentiable_iff.mp good.1).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt,
    fun g z ↦ ?_,ym,val,?_,?_⟩
  · simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using
      congrFun (good.2.1 _ ((width_dvd_iff Γ n).mp wid g)) z
  · have pos : 0 < (((h:ℕ)*r:ℕ):ℝ) := by exact_mod_cast hW
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)]
      with q nq small
    let z := ofComplex (Periodic.invQParam ((h:ℕ)*r:ℕ) q)
    have im := Periodic.im_invQParam_pos_of_norm_lt_one pos (mem_ball_zero_iff.mp small) (show q≠0 from nq)
    have par : Periodic.qParam ((h:ℕ)*r:ℕ) z=q := by
      simpa only [z,ofComplex_apply_of_im_pos im] using Periodic.qParam_right_inv pos.ne' (show q≠0 from nq)
    simpa only [val z,par] using all z
  · have ex (Z : PowerSeries ℂ) : seriesAt hW (expand r hr.ne' Z) = seriesAt h.property Z := by
      have e := embed_change h.property hr (algebraMap (PowerSeries ℂ) Laurent Z)
      rw [change_series,embed_series,embed_series] at e
      exact e
    have var := ex X
    rw [expand_X,map_pow] at var
    dsimp only [L]
    rw [map_mul,laurentAt_C,laurentAt_classical]
    change _ * embedAt hW ((algebraMap _ Laurent X)^((r:ℤ)*b)*algebraMap _ Laurent (C 1*B)) = _
    rw [map_mul,map_zpow₀,embed_series,embed_series,map_one,one_mul,show seriesAt hW B=seriesAt h.property S from ex S,
      _root_.zpow_mul,zpow_natCast,var,map_inv₀,map_natCast]
    ring

theorem weak_width {N : ℕ} (hn : 0<N) : (R N).toSubfield ≤ widthField (2*N) := by
  have inc : base ≤ widthField (2*N) := by
    apply Subfield.closure_le.mpr
    rintro x (rfl : x= _)
    apply generator_mem_width
    intro g z
    exact lambda_gamma_two ((width_dvd_iff (Gamma 2) (2*N)).mp
      (by rw [width_principal]; exact dvd_mul_right _ _) g) z
  let F := Subfield.extendScalars inc
  suffices h : R N ≤ F from h
  rw [R,ite_eq_right hn.ne']
  exact IntermediateField.adjoin_le_iff.mpr (fun x hx ↦ bounded_generator_width _ hx)

/-- Every weak element which also comes from any congruence modular function
already descends to level 2N with rational Fourier coefficients. -/
theorem weak_inter_tower_le {N : ℕ} (hn : 0<N) :
    (R N).toSubfield ⊓ tower ≤ (M N).toSubfield := by
  intro x hx
  have h := principal_of_widthField (x:=⟨x,hx.2⟩) (weak_width hn hx.1)
  rw [M,ite_eq_right hn.ne']
  exact ⟨⟨⟨x,hx.2⟩,h,rfl⟩,weak_rational N hx.1⟩

theorem weak_inter_principal {N k : ℕ} (hn : 0<N) (hk : 0<k) (inc : M N ≤ R N) :
    R N ⊓ M (N*k) = M N := by
  apply le_antisymm _ (le_inf inc (M_mono hn (Nat.mul_pos hn hk) (dvd_mul_right _ _)))
  intro x hx
  exact weak_inter_tower_le hn ⟨hx.1,M_le_tower (Nat.mul_pos hn hk) hx.2⟩

end OggCES.CDT.WeakFields
