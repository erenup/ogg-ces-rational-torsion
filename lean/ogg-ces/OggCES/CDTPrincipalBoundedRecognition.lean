import OggCES.Compat.UpperHalfPlanePeriod

import OggCES.CDTOrbitHolomorphic
import OggCES.CDTCommonCusp
import OggCES.ShiftedPairCDT

/-! Recognition of rational holomorphic principal-level functions with uniformly
bounded Laurent coefficients in the field of bounded-denominator weak forms. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence UpperHalfPlane ModularForm CongruenceSubgroup
  Function Filter PowerSeries MvPolynomial
open scoped MatrixGroups Topology Manifold

private theorem function_eq {i j : TowerGenerator} (hi : MDiff i.f) (hj : MDiff j.f)
    (eqn : i.value=j.value) : i.f=j.f := by
  let s : Fin 2 → TowerGenerator := ![i,j]
  let P : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 - MvPolynomial.X 1
  have van := (TowerGenerator.relation_order_iff s P).mp (by simp [s,P,eqn])
  ext z
  have loc := meromorphicOrderAt_eq_top_iff.mp (van z)
  have agree : i.f ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] j.f ∘ ofComplex := by
    filter_upwards [loc] with q h
    apply sub_eq_zero.mp
    simpa [s,P,Function.comp_def] using h
  have cont {f : ℍ → ℂ} (h : MDiff f) : ContinuousAt (f ∘ ofComplex) (z:ℂ) :=
    ((UpperHalfPlane.mdifferentiable_iff.mp h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).continuousAt
  simpa using tendsto_nhds_unique_of_eventuallyEq (cont hi).continuousWithinAt (cont hj).continuousWithinAt agree

private theorem at_principal_width {m : ℕ} (hm : 0 < m) {i : TowerGenerator} (hol : MDiff i.f)
    (fix : i.value ∈ slashFixed (Gamma m)) :
    ∃ w : SL(2,ℤ) → ℕ, (∀ g,0<w g) ∧ i.f ∈ weakForms (Gamma m) 0 w ∧
      ∃ a, Represents m i.f a ∧ embedAt hm a=i.value.val := by
  have inv (g : SL(2,ℤ)) (hg : g ∈ Gamma m) : i.f ∣[(0:ℤ)] g=i.f := by
    apply function_eq (i:=i.slash g) (j:=i) (hol.slash _ _) hol
    exact (modularSlash_value _ _).symm.trans (fix g hg)
  choose w wp cusp using i.modular.2.2
  have good : i.f ∈ weakForms (Gamma m) 0 w := ⟨hol,inv,cusp⟩
  have : NeZero m := ⟨hm.ne'⟩
  have cm := weak_branch_common_width hm (Γ:=Gamma m) (by rw [width_principal]) wp good 1
  obtain ⟨a,rep⟩ := meromorphic_slash_representative i.modular i.width.property i.represents 1 hm cm
  have repr : Represents m i.f a.val := by simpa using rep
  let j : TowerGenerator := ⟨⟨m,hm⟩,i.f,i.modular,a.val,repr⟩
  exact ⟨w,wp,good,a.val,repr,congrArg Subtype.val (TowerGenerator.value_eq_of_function_eq j i rfl)⟩

private theorem bounded_integer_coefficients {y : tower} (rat : y.val ∈ rationalCoefficients)
    (bounded : y.val ∈ boundedCoeffs) :
    ∃ d : ℕ+, ∀ q, ∃ a : ℤ, (a:ℂ)=(d:ℕ)*y.val.coeff q := by
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
  obtain ⟨n,nz,integ⟩ := bounded
  have pos : 0<n*n := mul_self_pos.mpr nz
  let d : ℕ+ := ⟨(n*n).toNat,Int.pos_iff_toNat_pos.mp pos⟩
  have dc : ((d:ℕ):ℂ)=(n:ℂ)*n := by exact_mod_cast Int.toNat_of_nonneg pos.le
  refine ⟨d,fun q ↦ ?_⟩
  let v : algebraicConstants := ⟨y.val.coeff q,mem_algebraicClosure_iff.mpr (tower_algebraic_coefficients y q)⟩
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) v).mpr (by
    intro σ
    have fixed := Subfield.mem_iInf.mp rat (complexLift σ).toRingEquiv
    apply Subtype.ext
    exact (complexLift_agrees σ v).symm.trans (congrArg (fun z : PuiseuxAmbient ↦ z.coeff q) fixed))
  have rv : (r:ℂ)=y.val.coeff q := by simpa using congrArg Subtype.val hr
  have ai : IsIntegral ℤ ((d:ℕ)*y.val.coeff q : ℂ) := by
    rw [dc,mul_assoc]
    apply (show IsIntegral ℤ (n:ℂ) from isIntegral_algebraMap).mul
    simpa only [HahnSeries.C_mul_eq_smul,HahnSeries.coeff_smul,smul_eq_mul] using integ q
  have inQ : IsIntegral ℤ (((d:ℕ):ℚ)*r) := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).mp
    change IsIntegral ℤ (algebraMap ℚ ℂ _)
    rw [map_mul,map_natCast]
    change IsIntegral ℤ ((d:ℕ)*(r:ℂ) : ℂ)
    rwa [rv]
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp inQ
  refine ⟨a,?_⟩
  simpa only [eq_intCast,Int.cast_ofNat,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,rv] using
    congrArg (fun a : ℚ ↦ (a:ℂ)) ha

private theorem principal_germ_sum {h : ℕ} (hh : 0<h) {f : ℍ → ℂ} (hol : MDiff f)
    {Y U : ℂ → ℂ} {b : ℤ} {c : ℂ} (v : ∀ z : ℍ, f z=Y (Periodic.qParam h z))
    (an : AnalyticAt ℂ U 0) (germ : Y =ᶠ[𝓝[≠] 0] fun q ↦ q^b*c*U q) :
    Expansion h (fun n ↦ (PowerSeries.C c*taylorAtZero U).coeff n)
      (fun z ↦ Periodic.qParam h z^(-b)*f z) := by
  let Q := fun z : ℍ ↦ Periodic.qParam h z
  let G := fun z : ℍ ↦ Q z^(-b)*f z
  have hQ : MDiff Q := Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe
  have hp (k : ℤ) : MDiff (fun z : ℍ ↦ Q z^k) := by
    cases k with
    | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using! hQ.pow n
    | negSucc n => simpa only [zpow_negSucc] using! (hQ.pow (n+1)).inv (fun z ↦ pow_ne_zero _ (Periodic.qParam_ne_zero _))
  have per : Periodic (G ∘ ofComplex) (h:ℝ) := by
    apply OggCES.Compat.periodic_comp_ofComplex
    intro z
    have shift := PadicDisc.shift_qParam hh one_pos h z
    have eqn : Q ((h:ℝ)+ᵥz)=Q z := by
      simpa [Q,(RationalTranslation.phase_primitive hh).pow_eq_one] using shift
    change Q _^(-b)*f _ = Q z^(-b)*f z
    simp only [v,eqn]
    rw [show Periodic.qParam h (((h:ℝ)+ᵥz : ℍ):ℂ) = _ from eqn]
  have germG : cuspFunction h G =ᶠ[𝓝[≠] 0] fun q ↦ c*U q := by
    have hr : 0<(h:ℝ) := by exact_mod_cast hh
    filter_upwards [self_mem_nhdsWithin,germ,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq eqn small
    obtain ⟨z,hz⟩ := exists_qParam_eq hh (mem_ball_zero_iff.mp small) (show q≠0 from nq)
    rw [← hz,eq_cuspFunction z hr.ne' per]
    dsimp only [G,Q]
    rw [v,hz,eqn,zpow_neg]
    field_simp [show q≠0 from nq]
  have ex := PadicDisc.expansion_of_analytic_germ hh ((hp (-b)).mul hol) per (analyticAt_const.mul an) germG
  simpa only [taylorAtZero_mul analyticAt_const an,PadicDisc.taylor_const] using! ex


private local instance : CharZero PuiseuxAmbient :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective

/-- Rational holomorphic representatives fixed at the stated principal level
belong to the actual bounded-denominator field at that same level. -/
theorem principal_bounded_mem_weak {N : ℕ} (hn : 0<N) {y : PuiseuxAmbient}
    (hy : y ∈ M N) (hol : HolomorphicRepresentative y) (bound : y ∈ boundedCoeffs) : y ∈ R N := by
  obtain ⟨i,hi,rfl⟩ := hol
  rw [M,if_neg hn.ne'] at hy
  obtain ⟨⟨j,hj,eqn⟩,rat⟩ := hy
  have ji : j=i.value := Subtype.ext eqn
  let hm := Nat.mul_pos (by decide : 0<2) hn
  obtain ⟨w,wp,good,a,rep,ea⟩ := at_principal_width hm hi (ji ▸ hj)
  obtain ⟨d,hd⟩ := bounded_integer_coefficients rat bound
  obtain ⟨Y,U,b,c,v,an,_,germ,_,rfl⟩ := rep
  let S := PowerSeries.C c * taylorAtZero U
  have grid (k : ℕ) : i.value.val.coeff (((b+k:ℤ):ℚ)/(2*N:ℕ)) = S.coeff k := by
    rw [← ea,← laurentAt_classical,classicalLaurent_germ,laurentAt_coeff_at]
    simp only [PadicDisc.pack,HahnSeries.coeff_single_mul,add_sub_cancel_left,
      HahnSeries.ofPowerSeries_apply_coeff,one_mul]
    rfl
  choose A hA using fun k : ℕ ↦ hd (((b+k:ℤ):ℚ)/(2*N:ℕ))
  have integral (k : ℕ) : (A k:ℂ)=(d:ℕ)*S.coeff k := (hA k).trans (congrArg (fun t : ℂ ↦ (d:ℕ)*t) (grid k))
  let B := PowerSeries.mk A
  have B_eq : B.map (Int.castRingHom ℂ) = (d:ℕ)*S := by
    calc
      _ = PowerSeries.C ((d:ℕ):ℂ)*S := by
        ext k
        simpa only [B,PowerSeries.coeff_map,coeff_mk,Int.coe_castRingHom,PowerSeries.coeff_C_mul] using! integral k
      _ = _ := by rw [map_natCast]
  rw [R,if_neg hn.ne']
  apply IntermediateField.subset_adjoin
  let : NeZero (2*N) := ⟨hm.ne'⟩
  refine ⟨Gamma (2*N),inferInstance,(by rw [width_principal]),w,wp,i.f,good,⟨2*N,hm⟩,d,b,B,dvd_rfl,?_,?_⟩
  · intro z
    have ex := (principal_germ_sum hm hi v an germ z).mul_left ((d:ℕ):ℂ)
    simpa only [B,coeff_mk,integral,S,mul_assoc] using! ex
  · change i.value.val = (seriesAt hm PowerSeries.X)^b * seriesAt hm (B.map (Int.castRingHom ℂ)) / (d:ℕ)
    rw [← ea,laurent,map_mul,map_zpow₀,embed_series,embed_series,B_eq]
    change _ * seriesAt hm S = _ * seriesAt hm ((d:ℕ)*S) / (d:ℕ)
    have clear : seriesAt hm ((d:ℕ)*S) = (d:ℕ)*seriesAt hm S := by
      rw [map_mul,map_natCast]
    rw [clear]
    have nd : ((d:ℕ):PuiseuxAmbient) ≠ 0 := Nat.cast_ne_zero.mpr d.property.ne'
    field_simp

end OggCES.CDT.WeakFields
