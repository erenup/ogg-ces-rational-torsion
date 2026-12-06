import OggCES.ComplexCuspOrbit
import OggCES.ComplexCuspSpecialization
import OggCES.GammaZeroCusps

/-! The residue of a normalized cusp germ is invariant under changes of
integral representative, including translation of the local parameter. -/

section
noncomputable section
namespace OggCES.J0.ComplexCusp
open Function Filter UpperHalfPlane ModularGroup CongruenceSubgroup GlobalTate FourierBaseChange
open DiscCenter ComplexFourier PlaneNormalization Polynomial
open scoped MatrixGroups Topology Polynomial
attribute [local instance] planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  polynomialOnPlane PlaneNormalization.planeTower
variable {N : ℕ} (hn : 0<N)
local notation "FF" => field ℂ N hn.ne'
local notation "B" => plane ℂ N hn.ne'

include hn in
theorem parameter_infty : Tendsto (parameterPoint N) (𝓝[≠] (0:ℂ)) atImInfty :=
  tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto (show (0:ℝ)<N by exact_mod_cast hn))

theorem plane_left (δ g : SL(2,ℤ)) (mem : δ∈Gamma0 N) : branch hn (δ*g)=branch hn g := by
  let := plane_fractionField ℂ N hn.ne'
  apply IsFractionRing.ringHom_ext (A:=B)
  intro b
  obtain ⟨P,rfl⟩ := polynomial_surjective hn b
  apply Subtype.ext
  rw [polynomial_germ,polynomial_germ]
  apply Germ.coe_eq.mpr
  filter_upwards with t
  simp only [evaluateOnGammaZero,mul_smul,analyticJ_invariant,analyticJ_dilate_invariant hn mem]

def rotation (N : ℕ) (k : ℤ) : Param (0:ℂ) where
  chart q := Periodic.qParam N k * q
  analytic := analyticAt_const.mul analyticAt_id
  center := mul_zero _
  punctured := tendsto_nhdsWithin_iff.mpr ⟨by
    have c : Continuous (fun q : ℂ ↦ Periodic.qParam N k * q) := by fun_prop
    simpa only [mul_zero] using (c.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with q nq; exact mul_ne_zero (Periodic.qParam_ne_zero (h:=(N:ℝ)) k) nq⟩

theorem branch_translation (g : SL(2,ℤ)) (k : ℤ) :
    branch hn (g*T^k) = (rotation N k).pull.comp (branch hn g) := by
  let := plane_fractionField ℂ N hn.ne'
  apply IsFractionRing.ringHom_ext (A:=B)
  intro b
  apply Subtype.ext
  change (branch hn (g*T^k) (algebraMap B FF b)).val =
    ((branch hn g (algebraMap B FF b)).val.compTendsto (rotation N k).chart (rotation N k).punctured)
  rw [branch_plane,branch_plane]
  apply Germ.coe_eq.mpr
  
  have nr : (0:ℝ)<N := by exact_mod_cast hn
  have pos : ∀ᶠ q in 𝓝[≠] (0:ℂ), 0 < (Periodic.invQParam N q).im :=
    (Periodic.invQParam_tendsto nr).eventually (show {z : ℂ | 0 < z.im} ∈ (Filter.comap Complex.im atTop) from
      Filter.preimage_mem_comap (Ioi_mem_atTop 0))
  filter_upwards [pos,self_mem_nhdsWithin] with q high nz
  let z := parameterPoint N q
  have coordinate : Periodic.qParam N (z:ℂ) = q := by
    change Periodic.qParam N (ofComplex (Periodic.invQParam N q):ℂ) = q
    rw [ofComplex_apply_of_im_pos high]
    exact Periodic.qParam_right_inv nr.ne' nz
  have translated : Periodic.qParam N ((T^k • z:ℍ):ℂ) = (rotation N k).chart q := by
    rw [modular_T_zpow_smul]
    change Periodic.qParam N ((k:ℂ)+(z:ℂ)) = Periodic.qParam N k * q
    rw [← coordinate]
    simp only [Periodic.qParam,mul_add,add_div,Complex.exp_add]
  have per := Periodic.eq_cuspFunction nr.ne' (plane_period hn g b) ((T^k • z:ℍ):ℂ)
  have nonzero : (rotation N k).chart q ≠ 0 := mul_ne_zero (Periodic.qParam_ne_zero (h:=(N:ℝ)) k) nz
  rw [translated,Periodic.cuspFunction_eq_of_nonzero _ _ nonzero] at per
  change planeFunction hn b ((g*T^k) • z) = planeFunction hn b (g • parameterPoint N ((rotation N k).chart q))
  simpa only [Function.comp_apply,ofComplex_apply,mul_smul,parameterPoint] using per.symm

theorem specialization_congr [NeZero N] {g h : SL(2,ℤ)} (same : gammaZeroCusp N g=gammaZeroCusp N h) :
    specialization hn g=specialization hn h := by
  obtain ⟨k,mem⟩ := (gammaZeroCusp_eq_iff_translation g h).mp same
  have e : branch hn (g*T^k)=branch hn h := by
    convert plane_left hn (g*T^k*h⁻¹) h mem using 2; group
  rw [branch_translation] at e
  ext a
  have lim : (branch hn g a.val).val.Tendsto (𝓝 (specialization hn g a)) := residueValue_spec _ _
  have pull := (rotation N k).limit _ lim
  change (((rotation N k).pull.comp (branch hn g)) a.val).val.Tendsto _ at pull
  rw [e] at pull
  exact TatePoint.unique_limit _ pull (residueValue_spec _ _)

end OggCES.J0.ComplexCusp
