import OggCES.ComplexNormalizedFiber
import OggCES.ActualIntegralUnitComparison
import OggCES.PlaneFractionModularity
import OggCES.MeromorphicGammaZeroField

/-! Embeddings of the full complex modular function field in the punctured
q-disc at each cusp, with the common width N. -/

section
noncomputable section
namespace OggCES.J0.ComplexCusp
open Function Filter UpperHalfPlane Polynomial ComplexFourier GlobalTate FourierBaseChange
open CongruenceSubgroup PlaneNormalization DiscCenter
open scoped MatrixGroups Topology Manifold Polynomial
attribute [local instance] planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  polynomialOnPlane PlaneNormalization.planeTower
variable {N : ℕ} (hn : 0<N)
local notation "K" => field ℂ N hn.ne'
local notation "B" => plane ℂ N hn.ne'

def parameterPoint (N : ℕ) (q : ℂ) : ℍ := ofComplex (Periodic.invQParam N q)

theorem parameter_germ (N : ℕ) (f : ℍ → ℂ) :
    cuspFunction N f =ᶠ[𝓝[≠] (0:ℂ)] f ∘ parameterPoint N := by
  filter_upwards [self_mem_nhdsWithin] with q nq
  exact Periodic.cuspFunction_eq_of_nonzero _ _ nq

include hn in
theorem zero_of_cusp_germ {f : ℍ → ℂ} (hol : MDiff f)
    (per : Periodic (f ∘ ofComplex) (N:ℝ)) (zero : f ∘ parameterPoint N =ᶠ[𝓝[≠] 0] 0) : f=0 := by
  have nr : (0:ℝ)<N := by exact_mod_cast hn
  have qlim := (Periodic.qParam_tendsto nr).comp tendsto_coe_atImInfty
  have van : ∀ᶠ z : ℍ in atImInfty, f z=0 := by
    filter_upwards [qlim.eventually ((parameter_germ N f).trans zero)] with z hz
    have value := Periodic.eq_cuspFunction nr.ne' per (z:ℂ)
    change cuspFunction N f (Periodic.qParam N (z:ℂ)) = 0 at hz
    simpa only [cuspFunction,value,comp_apply,ofComplex_apply] using hz
  obtain ⟨M,all⟩ := (atImInfty_mem _).mp van
  let t : ℝ := |M|+1
  have h : M<t := by dsimp [t]; linarith [le_abs_self M]
  let z : ℍ := ⟨Complex.I*t,by simpa [t] using (show 0 < |M| + 1 by positivity)⟩
  have iz : (z:ℂ).im=t := by simp [z]
  apply HeckeBranches.analytic_unique z hol mdifferentiable_const
  have near : ∀ᶠ u : ℂ in 𝓝 (z:ℂ), M<u.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show M < (z:ℂ).im from iz.symm ▸ h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds near,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u hu pos
  change f (ofComplex u) = 0
  rw [ofComplex_apply_of_im_pos pos]
  exact all ⟨u,pos⟩ hu.le

theorem plane_period (g : SL(2,ℤ)) (a : B) :
    Periodic ((fun z : ℍ ↦ planeFunction hn a (g • z)) ∘ ofComplex) (N:ℝ) := by
  have inv (γ : SL(2,ℤ)) (mem : γ∈Gamma0 N) (z : ℍ) : planeFunction hn a (γ • z)=planeFunction hn a z := by
    obtain ⟨P,rfl⟩ := polynomial_surjective hn a
    rw [planeFunction_polynomial]
    change evaluateOnGammaZero hn P (γ • z) = evaluateOnGammaZero hn P z
    simp only [evaluateOnGammaZero,analyticJ_invariant,analyticJ_dilate_invariant hn mem]
  let w := gammaZeroCuspWidth N g
  have dvd : w∣N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  obtain ⟨c,hc⟩ := dvd
  have eq : (c:ℂ)*((w:ℝ):ℂ)=((N:ℝ):ℂ) := by exact_mod_cast ((Nat.mul_comm _ _).trans hc.symm)
  rw [← eq]
  exact (RationalUnit.cuspPeriod hn inv g).nat_mul c

def cuspPlane (g : SL(2,ℤ)) : B →+* germs (0:ℂ) :=
  let f := RingHom.pi fun q : ℂ ↦ (Pi.evalRingHom _ (g • parameterPoint N q)).comp (planeFunction hn)
  ((Germ.coeRingHom (𝓝[≠] (0:ℂ))).comp f).codRestrict _ fun a ↦ by
    refine ⟨_,?_,rfl⟩
    obtain ⟨P,rfl⟩ := polynomial_surjective hn a
    change MeromorphicAt (fun q : ℂ ↦ planeFunction hn (polynomial hn P) (g • parameterPoint N q)) 0
    rw [planeFunction_polynomial]
    change MeromorphicAt (fun q : ℂ ↦ ((P.map (evalRingHom (analyticJ (g • parameterPoint N q)))).eval _)) 0
    simp only [analyticJ_invariant]
    apply bivar_mer
    · exact (MeromorphicAt.meromorphicAt_congr (parameter_germ N analyticJ)).mp (cusp_J_meromorphic N hn)
    · exact (MeromorphicAt.meromorphicAt_congr (parameter_germ N _)).mp
        (analyticJ_dilate_cusp N N hn hn g (dvd_mul_right ..)).1

theorem cuspPlane_injective (g : SL(2,ℤ)) : Injective (cuspPlane hn g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have eq := zero_of_cusp_germ hn (HeckeBranches.transform_holo hn g a) (plane_period hn g a)
    (Germ.coe_eq.mp (congrArg Subtype.val ha))
  apply (injective_iff_map_eq_zero _).mp (planeFunction_injective hn) a
  funext z
  simpa only [HeckeBranches.transform,smul_inv_smul,Pi.zero_apply] using congrFun eq (g⁻¹ • z)

/-- The cusp field embedding, before taking values of integral germs at zero. -/
def branch (g : SL(2,ℤ)) : K →+* germs (0:ℂ) :=
  letI := plane_fractionField ℂ N hn.ne'
  IsFractionRing.lift (cuspPlane_injective hn g)

theorem branch_plane (g : SL(2,ℤ)) (a : B) : branch hn g (algebraMap B K a)=cuspPlane hn g a := by
  let := plane_fractionField ℂ N hn.ne'
  exact IsFractionRing.lift_algebraMap (cuspPlane_injective hn g) a

end OggCES.J0.ComplexCusp
