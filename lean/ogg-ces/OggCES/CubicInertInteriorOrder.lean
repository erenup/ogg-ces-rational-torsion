import OggCES.CubicInertJUnit
import OggCES.CubicDeepInteriorOrder

/-! # The analytic and coarse divisibilities at levels with an inert divisor -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IsDedekindDomain Polynomial UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
  CubicCharacter IntegralFourier FourierDivisor TernaryUnits LargePrime
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- A rational factorization of j as a unit times a cube forces the scaling
of each lifted open-place order to be prime to three. -/
theorem lift_scale_of_j_split {N : ℕ} (np : 0 < N) (split : Splits (openDivisor np.ne') 3 (jUnit N))
    (v : HeightOneSpectrum (affineRing ℚ N np.ne')) (z : ℍ) (m : ℤ) (pos : 0 < m)
    (scale : ∀ x : field ℚ N np.ne', -log (interiorValuation np z x) =
      m * -log (v.valuation (field ℚ N np.ne') x)) : ¬ (3 : ℤ) ∣ m := by
  by_cases zero : analyticJ z = 0
  · obtain ⟨u,h,du,fac⟩ := split
    have dj : openDivisor np.ne' (jUnit N) = 3 • openDivisor np.ne' h := by
      rw [fac,map_add,du,map_nsmul,zero_add]
    have atv := DFunLike.congr_fun dj v
    change -log (v.valuation _ (functionHom np.ne' (rationalJ N))) = (3:ℕ) • (openDivisor np.ne' h) v at atv
    have coord : functionHom np.ne' (rationalJ N) = polynomialBase ℚ N np.ne' X := by
      apply Subtype.ext
      exact (polynomialBase_X ℚ N np.ne').symm
    have ord : -log (interiorValuation np z (functionHom np.ne' (rationalJ N))) = 3 := by
      rw [coord]
      simpa only [aeval_X,zero,if_true,jIndex,Nat.cast_ofNat] using interior_polynomial_order np X X_ne_zero separable_X z
    have eqn := (scale (functionHom np.ne' (rationalJ N))).symm.trans ord
    rw [atv,nsmul_eq_mul] at eqn
    let n := (openDivisor np.ne' h) v
    change m*(3*n) = 3 at eqn
    have cancel : (3:ℤ)*(m*n) = 3*1 := by calc
      (3:ℤ)*(m*n) = m*(3*n) := by ring
      _ = 3 := eqn
      _ = 3*1 := by norm_num
    have dvd : m ∣ (1:ℤ) := ⟨n,(mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) cancel).symm⟩
    exact fun d ↦ (by decide : ¬(3:ℤ) ∣ 1) (d.trans dvd)
  · obtain ⟨_,_,_,dvd⟩ := dilated_index_multiple np np (r := 1) one_pos (by simp) v z m pos scale
    have idp : dilatePoint 1 one_pos z = z := by apply UpperHalfPlane.ext; simp [dilatePoint]
    rw [idp] at dvd
    intro d
    have impossible := d.trans dvd
    unfold jIndex at impossible
    rw [if_neg zero] at impossible
    split_ifs at impossible <;> norm_num at impossible

/-- At every level with an inert divisor the cubic order condition on the upper
half-plane is equivalent to divisibility of the open divisor on X₀(N). -/
theorem open_iff_interior_inert {N s : ℕ} (np : 0 < N) (div : s ∣ N) (res : (s:ZMod 3)=2) (f : Functions N) :
    Allowed (openDivisor np.ne') 3 f ↔ InteriorMultiple 3 f := by
  refine ⟨interior_of_open np f,?_⟩
  intro inside
  apply (openDivisor_multiple_iff np.ne' f 3).mpr
  intro v
  obtain ⟨z,m,pos,_,scale⟩ := OpenPlace.closed_point_lift np v
  have e := inside z
  change (3:ℤ) ∣ -log (towerValuation z (rationalFixedEmbedding N f.toMul.val).val) at e
  rw [towerValuation_rational np,scale] at e
  exact ((show Prime (3:ℤ) by norm_num).dvd_mul.mp e).resolve_left
    (lift_scale_of_j_split np (splits_j_of_inert_divisor np div res) v z m pos scale)

end OggCES.J0.CubicDescent
