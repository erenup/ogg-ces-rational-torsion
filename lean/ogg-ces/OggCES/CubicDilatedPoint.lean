import OggCES.CubicInteriorCoordinate
import OggCES.OpenPlaceComplexLift
import OggCES.InteriorReflectOrders
import OggCES.DegeneracyPullback

/-! # Complex lifts of a closed point along the degeneracy z ↦ rz -/

noncomputable section
set_option maxHeartbeats 250000
namespace OggCES.J0.CubicDescent
open IsDedekindDomain Polynomial UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

theorem valuation_inclusion {M N r : ℕ} (mp : 0<M) (np : 0<N) (rp : 0<r) (lev : r*M ∣ N)
    (z : ℍ) (x : field ℚ M mp.ne') :
    interiorValuation np z (Degeneracy.inclusion mp.ne' np.ne' rp.ne' lev x) =
      interiorValuation mp (dilatePoint r rp z) x := by
  obtain ⟨v,rfl⟩ := (Degeneracy.fourierEquiv mp.ne').surjective x
  change interiorValuation np z (Degeneracy.inclusion _ _ _ _ (FourierDivisor.function mp.ne' v)) =
    interiorValuation mp _ (FourierDivisor.function mp.ne' v)
  rw [Degeneracy.inclusion_function]
  have up := towerValuation_rational np (IntegralFourier.degeneracy rp.ne' lev v) z
  have down := towerValuation_rational mp v (dilatePoint r rp z)
  have e := towerValuation_divide rp (rationalFixedEmbedding N (IntegralFourier.degeneracy rp.ne' lev v)).val
    (dilatePoint r rp z)
  rw [divide_degeneracy,divide_dilatePoint] at e
  exact up.symm.trans (e.symm.trans down)

private theorem ramification_positive {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] (i : A →+* B) (hi : Function.Injective i) (fin : i.Finite)
    (u : HeightOneSpectrum A) (v : HeightOneSpectrum B) (hUnder : u.asIdeal = v.asIdeal.comap i) :
    letI := i.toAlgebra
    0 < u.asIdeal.ramificationIdx' v.asIdeal := by
  let := i.toAlgebra
  let : Module.Finite A B := fin
  let : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let : v.asIdeal.LiesOver u.asIdeal := ⟨hUnder⟩
  rw [Ideal.ramificationIdx'_eq_ramificationIdx u.asIdeal v.asIdeal u.ne_bot]
  exact v.asIdeal.ramificationIdx_pos A

private theorem downstairs_positive {M : ℕ} (mp : 0<M) (w : HeightOneSpectrum (affineRing ℚ M mp.ne'))
    (P : ℚ[X]) (nz : polynomialBase ℚ M mp.ne' P ≠ 0)
    (mem : algebraMap ℚ[X] (affineRing ℚ M mp.ne') P ∈ w.asIdeal) :
    0 < -log (w.valuation (field ℚ M mp.ne') (polynomialBase ℚ M mp.ne' P)) := by
  let K := field ℚ M mp.ne'
  let R := affineRing ℚ M mp.ne'
  let a := algebraMap ℚ[X] R P
  have small := (w.valuation_lt_one_iff_mem (K:=K) a).mpr mem
  change w.valuation K (algebraMap R K a) < 1 at small
  have base : algebraMap R K a = polynomialBase ℚ M mp.ne' P :=
    (IsScalarTower.algebraMap_apply ℚ[X] R K P).symm
  have val_lt := lt_of_eq_of_lt (congrArg (w.valuation K) base.symm) small
  have nu := (map_ne_zero (w.valuation K)).mpr nz
  exact neg_pos.mpr (exp_lt_exp.mp (by rwa [exp_log nu,exp_zero]))

private theorem positive_polynomial {M N r : ℕ} (mp : 0<M) (np : 0<N) (rp : 0<r) (lev : r*M ∣ N)
    (v : HeightOneSpectrum (affineRing ℚ N np.ne')) (P : ℚ[X]) (nz : polynomialBase ℚ M mp.ne' P ≠ 0)
    (mem : algebraMap ℚ[X] (affineRing ℚ M mp.ne') P ∈ (Degeneracy.point mp.ne' np.ne' rp.ne' lev v).asIdeal) :
    0 < -log (v.valuation (field ℚ N np.ne') (Degeneracy.inclusion mp.ne' np.ne' rp.ne' lev
      (polynomialBase ℚ M mp.ne' P))) := by
  let i := Degeneracy.affineInclusion mp.ne' np.ne' rp.ne' lev
  let j := Degeneracy.inclusion mp.ne' np.ne' rp.ne' lev
  let w := Degeneracy.point mp.ne' np.ne' rp.ne' lev v
  have inj : Function.Injective i := fun x y e ↦ Subtype.ext (j.injective (congrArg Subtype.val e))
  have pos : 0 < Degeneracy.ramification mp.ne' np.ne' rp.ne' lev v :=
    ramification_positive i inj (Degeneracy.finite_extension mp.ne' np.ne' rp.ne' lev) w v rfl
  exact lt_of_lt_of_eq (mul_pos (Int.natCast_pos.mpr pos) (downstairs_positive mp w P nz mem))
    (Degeneracy.pull_order mp.ne' np.ne' rp.ne' lev v (polynomialBase ℚ M mp.ne' P)).symm

/-- A closed point contracts to a finite point of the lower j-line. At
any complex lift its order scaling divides the analytic ramification
index of j(rz). -/
theorem dilated_index_multiple {M N r : ℕ} (mp : 0<M) (np : 0<N) (rp : 0<r) (lev : r*M ∣ N)
    (v : HeightOneSpectrum (affineRing ℚ N np.ne')) (z : ℍ) (m : ℤ) (pos : 0 < m)
    (scale : ∀ x : field ℚ N np.ne', -log (interiorValuation np z x) =
      m * -log (v.valuation (field ℚ N np.ne') x)) :
    ∃ P : ℚ[X], Irreducible P ∧ aeval (analyticJ (dilatePoint r rp z)) P = 0 ∧
      m ∣ (jIndex (dilatePoint r rp z) : ℤ) := by
  let w := Degeneracy.point mp.ne' np.ne' rp.ne' lev v
  obtain ⟨P,z₀,ir,root,below⟩ := OpenPlace.below_polynomial mp w
  let t := polynomialBase ℚ M mp.ne' P
  let u := Degeneracy.inclusion mp.ne' np.ne' rp.ne' lev t
  have nt : t ≠ 0 := by
    obtain ⟨k,_,_,hk⟩ := polynomial_order_j mp P ir.ne_zero ir.separable z₀ root
    intro zero
    change interiorValuation mp z₀ t = _ at hk
    rw [zero,map_zero] at hk
    exact exp_ne_zero hk.symm
  have pos_u := positive_polynomial mp np rp lev v P nt ((below P).mpr dvd_rfl)
  let w' := dilatePoint r rp z
  have e : (if aeval (analyticJ w') P = 0 then (jIndex w' : ℤ) else 0) =
      m * -log (v.valuation (field ℚ N np.ne') u) :=
    (interior_polynomial_order mp P ir.ne_zero ir.separable w').symm.trans
      ((congrArg (fun v ↦ -log v) (valuation_inclusion mp np rp lev z t)).symm.trans (scale u))
  have root' : aeval (analyticJ (dilatePoint r rp z)) P = 0 := by
    by_contra bad
    have no : ¬aeval (analyticJ w') P = 0 := bad
    rw [if_neg no] at e
    exact (mul_pos pos pos_u).ne' e.symm
  refine ⟨P,ir,root',-log (v.valuation (field ℚ N np.ne') u),?_⟩
  exact (if_pos (show aeval (analyticJ w') P = 0 from root')).symm.trans e

end OggCES.J0.CubicDescent
