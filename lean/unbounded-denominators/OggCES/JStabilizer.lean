module

public import OggCES.AnalyticJ
public import OggCES.EtaCusps

/-! # The exact level of the analytic pair (j(z), j(Nz))

Comparing the Laurent pole orders of j(Nγz) and j(Nz) at infinity recovers
the lower-left divisibility condition defining Γ₀(N).
-/

@[expose] public section
noncomputable section

namespace OggCES.J0

open UpperHalfPlane Function Filter
open scoped MatrixGroups Topology

def dilatePoint (d : ℕ) (hd : 0 < d) (z : ℍ) : ℍ :=
  ⟨(d : ℂ)*z, by simpa [Complex.mul_im] using mul_pos (show (0:ℝ)<d by exact_mod_cast hd) z.im_pos⟩

/-- The denominator and numerator in the j-fraction have weight twelve,
so the change of basis contributes no automorphy factor. -/
theorem analyticJ_dilate_split (d : ℕ) (hd : 0 < d) (g : SL(2,ℤ)) (s : CuspSplit d g) (z : ℍ) :
    analyticJ (dilatePoint d hd (g • z)) = analyticJ (s.arg z) := by
  have he : s.h • s.arg z = dilatePoint d hd (g • z) := UpperHalfPlane.ext (s.mobius z).1
  rw [← he,analyticJ_invariant]

/-- Exact cusp pole order of j(dγz) in each admissible local q-parameter. -/
theorem analyticJ_dilate_cusp (d W : ℕ) (hd : 0 < d) (hW : 0 < W) (g : SL(2,ℤ))
    (period : (d : ℤ) ∣ (W : ℤ)*(g 1 0)^2) :
    let F := cuspFunction W (fun z : ℍ ↦ analyticJ (dilatePoint d hd (g • z)))
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = (-(dilatedCuspOrder W d g : ℤ) : ℤ) := by
  classical
  obtain ⟨s⟩ := split_nonempty d hd g
  let M := dilatedCuspOrder W d g
  let c := Periodic.qParam 1 ((s.t : ℂ)/s.k)
  have hc : c ≠ 0 := Periodic.qParam_ne_zero _
  have hM : M ≠ 0 := fun e ↦ by
    have h := s.exponent_mul period
    change M * s.k = W*s.a at h
    exact (Nat.mul_ne_zero hW.ne' s.apos.ne') (by simpa [e] using h.symm)
  let V := fun q : ℂ ↦ analyticJUnit (c*q^M)/c
  have hV : AnalyticAt ℂ V 0 := by
    have ha : AnalyticAt ℂ analyticJUnit (c*(0:ℂ)^M) := by simpa [hM] using analyticJUnit_analytic
    exact (ha.comp (f := fun q : ℂ ↦ c*q^M) (by fun_prop)).div analyticAt_const hc
  have V0 : V 0 ≠ 0 := by simp [V,hM,hc]
  let h := fun z : ℍ ↦ analyticJ (dilatePoint d hd (g • z))
  have fact (z : ℍ) : h z = (Periodic.qParam W z)^(-(M:ℤ)) * V (Periodic.qParam W z) := by
    change analyticJ (dilatePoint d hd (g • z)) = _
    rw [analyticJ_dilate_split d hd g s z,analyticJ_eq_unit_div_q,s.q_arg period hW]
    simp only [V,c,M,zpow_neg,zpow_natCast,div_eq_mul_inv,mul_inv_rev]
    ring
  have germ : ∀ᶠ q : ℂ in 𝓝[≠] 0, cuspFunction W h q = (q-0)^(-(M:ℤ)) • V q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q h0 hq
    have hq0 : q ≠ 0 := h0
    have hw : (0 : ℝ)<W := by exact_mod_cast hW
    have hz := Periodic.im_invQParam_pos_of_norm_lt_one hw (mem_ball_zero_iff.mp hq) hq0
    let z : ℍ := ⟨Periodic.invQParam W q,hz⟩
    have hval : cuspFunction W h q = h z := by
      simpa [z,ofComplex_apply_of_im_pos hz] using!
        Periodic.cuspFunction_eq_of_ne_zero (W : ℝ) (h ∘ ofComplex) hq0
    rw [hval,fact]
    simp [z,Periodic.qParam_right_inv hw.ne' hq0]
  have hm := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨_,V,hV,germ⟩
  exact ⟨hm,(meromorphicOrderAt_eq_int_iff hm).mpr ⟨V,hV,V0,germ⟩⟩

/-- Every matrix in Γ₀(N) leaves j(Nz) invariant under its analytic action. -/
theorem analyticJ_dilate_invariant {N : ℕ} (hN : 0 < N) {g : SL(2,ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    analyticJ (dilatePoint N hN (g • z)) = analyticJ (dilatePoint N hN z) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.mp hg)
  let h : SL(2,ℤ) := ⟨!![g 0 0,(N:ℤ)*g 0 1; k,g 1 1], by
    rw [Matrix.det_fin_two_of]
    have det := g.property
    rw [Matrix.det_fin_two,hk] at det
    linear_combination det⟩
  have den : (k:ℂ)*((N:ℂ)*z)+g 1 1 = (g 1 0 : ℂ)*z+g 1 1 := by
    rw [hk]
    push_cast
    ring
  have action : h • dilatePoint N hN z = dilatePoint N hN (g • z) := by
    apply UpperHalfPlane.ext
    change ((h • dilatePoint N hN z : ℍ) : ℂ) = (N:ℂ)*((g • z : ℍ):ℂ)
    rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
    simp [dilatePoint,h,den]
    ring
  rw [← action,analyticJ_invariant]

/-- The stabilizer of the pair (j(z), j(Nz)) in SL₂(ℤ) is exactly Γ₀(N). -/
theorem analyticJ_pair_stabilizer (N : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) :
    (∀ z : ℍ, (analyticJ (g • z),analyticJ (dilatePoint N hN (g • z))) =
      (analyticJ z,analyticJ (dilatePoint N hN z))) ↔ g ∈ CongruenceSubgroup.Gamma0 N := by
  refine ⟨fun h ↦ ?_, fun hg z ↦ Prod.ext (analyticJ_invariant g z) (analyticJ_dilate_invariant hN hg z)⟩
  have hg := (analyticJ_dilate_cusp N N hN hN g (dvd_mul_right ..)).2
  have h1 := (analyticJ_dilate_cusp N N hN hN 1 (dvd_mul_right ..)).2
  have e : (fun z : ℍ ↦ analyticJ (dilatePoint N hN (g • z))) =
      (fun z : ℍ ↦ analyticJ (dilatePoint N hN ((1 : SL(2,ℤ)) • z))) := by
    funext z
    simpa using congrArg Prod.snd (h z)
  rw [e,h1] at hg
  have hp : dilatedCuspOrder N N g = dilatedCuspOrder N N 1 := by exact_mod_cast (neg_injective (WithTop.coe_inj.mp hg)).symm
  rw [dilatedCuspOrder_eq_gcd N N hN g,dilatedCuspOrder_eq_gcd N N hN 1] at hp
  have sq : (N.gcd (g 1 0).natAbs)^2 = N^2 := by simpa [Nat.mul_div_cancel_left _ hN] using hp
  have gd : N.gcd (g 1 0).natAbs = N := Nat.pow_left_injective (by decide : 2 ≠ 0) sq
  rw [CongruenceSubgroup.Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.mpr (gd ▸ Nat.gcd_dvd_right N (g 1 0).natAbs)

end OggCES.J0
