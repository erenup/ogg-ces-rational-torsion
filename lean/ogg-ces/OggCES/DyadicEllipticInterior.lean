import OggCES.CommonEllipticStabilizer
import OggCES.CDTLambdaJ
import OggCES.CubicDilatedPoint
import OggCES.CubicInteriorOrders
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Even interior orders at the order-two elliptic points of X₀(N) -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IsDedekindDomain UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
  CubicCharacter IntegralFourier FourierDivisor LargePrime CubicDescent Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- Both modular coordinates above 1728 yield a trace-zero element of the
level stabilizer. Its lower diagonal entry squares to −1 modulo the level. -/
theorem stabilizer_at_common_1728 {N : ℕ} (np : 0 < N) (z : ℍ) (first : analyticJ z = 1728)
    (last : analyticJ (dilatePoint N np z) = 1728) :
    ∃ g : Gamma0 N, g.val • z = z ∧ (g.val 1 1 : ZMod N)^2 = -1 := by
  obtain ⟨g,fixed,tr,_⟩ := common_coordinate_stabilizer np UpperHalfPlane.I z S CDTLambdaCoordinate.S_fixed_I
    (CDTLambdaCoordinate.analyticJ_at_I.trans first.symm) (CDTLambdaCoordinate.analyticJ_at_I.trans last.symm)
  have zero : g.val 0 0 + g.val 1 1 = 0 :=
    (Matrix.trace_fin_two _).symm.trans (tr.trans (by decide : S.val.trace = 0))
  have cz : (g.val 1 0 : ZMod N) = 0 := Gamma0_mem.mp g.property
  have det := congrArg (Int.cast (R:=ZMod N)) ((det_fin_two g.val.val).symm.trans g.val.property)
  have ad : (g.val 0 0 : ZMod N)*(g.val 1 1 : ZMod N) = 1 := by simpa [cz] using det
  have tr0 : (g.val 0 0 : ZMod N)+(g.val 1 1 : ZMod N) = 0 := by
    simpa using congrArg (Int.cast (R:=ZMod N)) zero
  exact ⟨g,fixed,by linear_combination (g.val 1 1 : ZMod N)*tr0 - ad⟩

/-- Even ramification of a lifted place is exactly double, and both j coordinates
must take the elliptic value 1728. -/
theorem coordinates_of_even_scale {N : ℕ} (np : 0 < N)
    (v : HeightOneSpectrum (affineRing ℚ N np.ne')) (z : ℍ) (m : ℤ) (pos : 0 < m)
    (scale : ∀ x : field ℚ N np.ne', -log (interiorValuation np z x) =
      m * -log (v.valuation (field ℚ N np.ne') x)) (two : (2:ℤ) ∣ m) :
    m = 2 ∧ analyticJ z = 1728 ∧ analyticJ (dilatePoint N np z) = 1728 := by
  have at_coord (w : ℍ) (idx : m ∣ (jIndex w : ℤ)) : analyticJ w = 1728 ∧ m = 2 := by
    have ell : analyticJ w = 1728 := by
      by_contra ne
      have bad := two.trans idx
      unfold jIndex at bad
      split_ifs at bad <;> norm_num [ne] at *
    have nz : analyticJ w ≠ 0 := by rw [ell]; norm_num
    have bound : m ∣ (2:ℤ) := by simpa [jIndex,nz,ell] using idx
    exact ⟨ell,le_antisymm (Int.le_of_dvd (by decide) bound) (Int.le_of_dvd pos two)⟩
  obtain ⟨_,_,_,jz⟩ := dilated_index_multiple np np (r:=1) one_pos (by simp) v z m pos scale
  have idp : dilatePoint 1 one_pos z = z := by apply UpperHalfPlane.ext; simp [dilatePoint]
  rw [idp] at jz
  obtain ⟨_,_,_,jN⟩ := dilated_index_multiple (M:=1) one_pos np np (by simp) v z m pos scale
  exact ⟨(at_coord z jz).2,(at_coord z jz).1,(at_coord _ jN).1⟩

/-- In the absence of a square root of −1 modulo N, even orders on the upper
half-plane descend to even orders at every open place of the coarse curve. -/
theorem open_iff_even_interior {N : ℕ} (np : 0 < N) (noRoot : ¬ ∃ d : ZMod N, d^2 = -1)
    (f : Functions N) : Allowed (openDivisor np.ne') 2 f ↔ InteriorMultiple 2 f := by
  refine ⟨interior_of_open np f,?_⟩
  intro inside
  apply (openDivisor_multiple_iff np.ne' f 2).mpr
  intro v
  obtain ⟨z,m,pos,_,scale⟩ := OpenPlace.closed_point_lift np v
  have e := inside z
  change (2:ℤ) ∣ -log (towerValuation z (rationalFixedEmbedding N f.toMul.val).val) at e
  rw [towerValuation_rational np,scale] at e
  refine ((by norm_num : Prime (2:ℤ)).dvd_mul.mp e).resolve_left ?_
  intro even
  obtain ⟨_,first,last⟩ := coordinates_of_even_scale np v z m pos scale even
  obtain ⟨g,_,sq⟩ := stabilizer_at_common_1728 np z first last
  exact noRoot ⟨_,sq⟩

private theorem root_mod_dvd {q N : ℕ} (dq : q ∣ N) {d : ZMod N} (root : d^2 = -1) :
    (ZMod.castHom dq (ZMod q) d)^2 = -1 := by
  simpa only [map_pow,map_neg,map_one] using congrArg (ZMod.castHom dq (ZMod q)) root

theorem no_root_neg_one_of_four {N : ℕ} (four : 4 ∣ N) : ¬ ∃ d : ZMod N, d^2 = -1 := by
  rintro ⟨d,eqn⟩
  exact (by decide : ¬ ∃ x : ZMod 4, x^2 = -1) ⟨_,root_mod_dvd four eqn⟩

theorem no_root_neg_one_of_inert {p N : ℕ} [Fact p.Prime] (dp : p ∣ N) (inert : p % 4 = 3) :
    ¬ ∃ d : ZMod N, d^2 = -1 := by
  rintro ⟨d,eqn⟩
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (root_mod_dvd dp eqn) inert

end OggCES.J0.DyadicCharacter
