module

public import OggCES.PlaneNormalization
public import OggCES.FourierDivisorToDisc
public import OggCES.ComplexPrincipal

/-! Evaluating the same rational affine curve on the complex upper half-plane.
Polynomial relations agree by convergence of the actual q-expansions and
uniqueness for analytic functions on the connected upper half-plane. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.ComplexFourier

open Function Filter UpperHalfPlane Polynomial WithZero IsDedekindDomain
open FourierBaseChange GlobalTate
open scoped Polynomial RatFunc Topology Manifold MatrixGroups
attribute [local instance] FourierBaseChange.planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg
  GlobalTate.scalarTower GlobalTate.finiteField GlobalTate.separable

variable {N : ℕ} (hn : 0 < N)

def polynomial : ℂ[X][X] →+* plane ℂ N hn.ne' :=
  eval₂RingHom (eval₂RingHom (algebraMap ℂ _) (PlaneNormalization.first ℂ N hn.ne'))
    (PlaneNormalization.second ℂ N hn.ne')

theorem polynomial_val (P : ℂ[X][X]) : (polynomial hn P).val =
    LaurentDescent.eval₂vars (j ℂ) (jN ℂ N hn.ne') P := by
  let A := plane ℂ N hn.ne'
  change A.val.toRingHom (polynomial hn P) = _
  unfold polynomial LaurentDescent.eval₂vars
  simp only [coe_eval₂RingHom,hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp [LaurentSeries.algebraMap_apply]
  · simp

theorem polynomial_surjective : Surjective (polynomial hn) := by
  intro x
  obtain ⟨P,h⟩ := LaurentDescent.polynomial_range x.property
  exact ⟨P,Subtype.ext ((polynomial_val hn P).trans h)⟩

def evaluate : ℂ[X][X] →+* (ℍ → ℂ) :=
  RingHom.pi fun z ↦ (evalRingHom (analyticJ (dilatePoint N hn z))).comp
    (mapRingHom (evalRingHom (analyticJ z)))

theorem preserves_relations (P : ℂ[X][X]) : polynomial hn P = 0 ↔ evaluate hn P = 0 := by
  constructor
  · intro h
    funext w
    have hs := LaurentEvaluation.eval_poly hn P w
    change LaurentEvaluation.Evaluates (LaurentDescent.eval₂vars (j ℂ) (jN ℂ N hn.ne') P) _ _ at hs
    rw [← polynomial_val hn P,h] at hs
    change evaluateOnGammaZero hn P w = (0 : ℂ)
    exact (show HasSum (fun _ : ℤ ↦ (0 : ℂ)) (evaluateOnGammaZero hn P w) by simpa [LaurentEvaluation.Evaluates] using hs).unique hasSum_zero
  · intro h
    apply Subtype.ext
    rw [polynomial_val]
    exact LaurentEvaluation.eval₂vars_eq_zero hn P (congrFun h)

def planeFunction : plane ℂ N hn.ne' →+* (ℍ → ℂ) :=
  RingHom.liftOfSurjective (polynomial hn) (polynomial_surjective hn)
    ⟨evaluate hn, fun P h ↦ (preserves_relations hn P).mp h⟩

@[simp] theorem planeFunction_polynomial (P : ℂ[X][X]) :
    planeFunction hn (polynomial hn P) = evaluate hn P := by
  exact RingHom.liftOfSurjective_comp_apply _ _ _ P

theorem planeFunction_holomorphic (a : plane ℂ N hn.ne') : MDiff (planeFunction hn a) := by
  obtain ⟨P,rfl⟩ := polynomial_surjective hn a
  rw [planeFunction_polynomial]
  exact evaluateOnGammaZero_holomorphic hn P

theorem planeFunction_injective : Injective (planeFunction hn) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro a ha
  obtain ⟨P,rfl⟩ := polynomial_surjective hn a
  exact (preserves_relations hn P).mpr (by simpa using ha)

variable (z : ℍ)

theorem planeAnalytic (a : plane ℂ N hn.ne') : AnalyticAt ℂ (planeFunction hn a ∘ ofComplex) (z:ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp (planeFunction_holomorphic hn a)).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))

def planeGerm : plane ℂ N hn.ne' →+* DiscCenter.germs (z:ℂ) :=
  let f : plane ℂ N hn.ne' →+* (ℂ → ℂ) := RingHom.pi fun x ↦ (Pi.evalRingHom _ (ofComplex x)).comp (planeFunction hn)
  ((Germ.coeRingHom (𝓝[≠] (z:ℂ))).comp f).codRestrict _ fun a ↦
    ⟨_,(planeAnalytic hn z a).meromorphicAt,rfl⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem planeGerm_injective : Injective (planeGerm hn z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have h : planeFunction hn a ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] 0 := Germ.coe_eq.mp (congrArg Subtype.val ha)
  apply (injective_iff_map_eq_zero _).mp (planeFunction_injective hn) a
  have hol := (UpperHalfPlane.mdifferentiable_iff.mp (planeFunction_holomorphic hn a)).analyticOnNhd isOpen_upperHalfPlaneSet
  have glob := hol.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected z.im_pos h.frequently
  funext w
  simpa only [comp_apply,ofComplex_apply,Pi.zero_apply] using glob w.im_pos

/-- The embedding into the actual meromorphic germs at an upper-half-plane point. -/
def realization : field ℂ N hn.ne' →+* DiscCenter.germs (z:ℂ) :=
  letI := plane_fractionField ℂ N hn.ne'
  IsFractionRing.lift (planeGerm_injective hn z)

theorem realization_regular (a : plane ℂ N hn.ne') :
    realization hn z (algebraMap _ _ a) = planeGerm hn z a := by
  let := plane_fractionField ℂ N hn.ne'
  exact IsFractionRing.lift_algebraMap (planeGerm_injective hn z) _

end OggCES.J0.ComplexFourier
