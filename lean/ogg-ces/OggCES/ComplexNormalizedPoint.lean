import OggCES.ComplexModuliDiscriminant
import OggCES.TateRationalPoint

/-! Every marked complex torus gives a complex point of the affine
normalization, also at a singular point of the modular equation. -/

section
noncomputable section

namespace OggCES.J0.DiscCenter
open Filter
open scoped Topology

variable {L : Type*} [NontriviallyNormedField L] (β : L)
local notation "V" => Valuation.valuationSubring (germValuation β)

def residueValue (a : V) := (TatePoint.exists_limit a.val a.property).choose

theorem residueValue_spec (a : V) : a.val.val.Tendsto (𝓝 (residueValue β a)) :=
  (TatePoint.exists_limit a.val a.property).choose_spec

def residueMap : V →+* L where
  toFun := residueValue β
  map_one' := TatePoint.unique_limit _ (residueValue_spec β 1) (show (1 : Germ (𝓝[≠] β) L).Tendsto (𝓝 1) from tendsto_const_nhds)
  map_zero' := TatePoint.unique_limit _ (residueValue_spec β 0) (show (0 : Germ (𝓝[≠] β) L).Tendsto (𝓝 0) from tendsto_const_nhds)
  map_add' a b := TatePoint.unique_limit _ (residueValue_spec β (a+b))
    (TatePoint.sum_limit L _ _ (residueValue_spec β a) (residueValue_spec β b))
  map_mul' a b := TatePoint.unique_limit _ (residueValue_spec β (a*b))
    (TatePoint.prod_limit L _ _ (residueValue_spec β a) (residueValue_spec β b))

end OggCES.J0.DiscCenter

namespace OggCES.J0.ComplexNormalizedPoint
open ComplexFourier PlaneNormalization GlobalTate FourierBaseChange DiscCenter
open Function Filter UpperHalfPlane Polynomial
open scoped Topology Polynomial Manifold MatrixGroups
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable FourierBaseChange.planeAlgebra
variable {N : ℕ} (hn : 0<N)
local notation "A" => regular ℂ N hn.ne'
local notation "B" => plane ℂ N hn.ne'
local notation "K" => field ℂ N hn.ne'

def planeInclusion : B →+* A :=
  (algebraMap B K).codRestrict _ fun a ↦
    (SetLike.ext_iff.mp (normalization_eq ℂ N hn.ne') _).mpr (isIntegral_algebraMap (x:=a))

theorem bounded (z : ℍ) (x : A) : germValuation (z:ℂ) (realization hn z x.val) ≤ 1 := by
  let v := (germValuation (z:ℂ)).comap (realization hn z)
  apply @bounded_integral_closure B K _ _ _ v _ _ ((SetLike.ext_iff.mp (normalization_eq ℂ N hn.ne') _).mp x.property)
  intro a
  change germValuation (z:ℂ) (realization hn z (algebraMap B K a)) ≤ 1
  rw [realization_regular]
  exact (expNegOrder_anti (planeAnalytic hn z a).meromorphicOrderAt_nonneg).trans_eq rfl

def evalRing (z : ℍ) : A →+* ℂ :=
  (residueMap (z:ℂ)).comp (((realization hn z).comp (regular ℂ N hn.ne').val.toRingHom).codRestrict _ (bounded hn z))

private theorem evalRing_plane (z : ℍ) (a : B) :
    evalRing hn z (planeInclusion hn a) = planeFunction hn a z := by
  apply TatePoint.unique_limit _ (residueValue_spec (z:ℂ) _)
  change (realization hn z (algebraMap B K a)).val.Tendsto _
  rw [realization_regular]
  apply Germ.coe_tendsto.mpr
  change Tendsto (planeFunction hn a ∘ ofComplex) (𝓝[≠] (z:ℂ)) (𝓝 (planeFunction hn a z))
  have h := (planeAnalytic hn z a).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={((z:ℂ))}ᶜ))
  simpa only [comp_apply,ofComplex_apply] using h

def evaluation (z : ℍ) : A →ₐ[ℂ] ℂ where
  toRingHom := evalRing hn z
  commutes' c := by
    let P : ℂ[X][X] := C (C c)
    have hc : planeInclusion hn (polynomial hn P) = algebraMap ℂ A c := by
      apply Subtype.ext
      apply Subtype.ext
      simp only [P,polynomial,coe_eval₂RingHom,eval₂_C]
      rfl
    change evalRing hn z (algebraMap ℂ A c) = c
    rw [← hc,evalRing_plane,planeFunction_polynomial]
    change ((P.map (evalRingHom (analyticJ z))).eval _) = c
    simp [P]

theorem evaluation_plane (z : ℍ) (a : B) :
    evaluation hn z (planeInclusion hn a) = planeFunction hn a z := evalRing_plane hn z a

theorem plane_coordinates (z : ℍ) :
    evaluation hn z (planeInclusion hn (first ℂ N hn.ne')) = analyticJ z ∧
    evaluation hn z (planeInclusion hn (second ℂ N hn.ne')) = analyticJ (dilatePoint N hn z) := by
  have x : polynomial hn (C X) = first ℂ N hn.ne' := by simp [polynomial]
  have y : polynomial hn X = second ℂ N hn.ne' := by simp [polynomial]
  rw [← x,← y,evaluation_plane,evaluation_plane,planeFunction_polynomial,planeFunction_polynomial]
  change ((C X : ℂ[X][X]).map _).eval _ = _ ∧ ((X : ℂ[X][X]).map _).eval _ = _
  simp

end OggCES.J0.ComplexNormalizedPoint
