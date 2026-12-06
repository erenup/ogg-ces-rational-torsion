import OggCES.CubicEllipticStabilizer
import OggCES.CubicEllipticBranches
import OggCES.CubicEllipticOrbitSum
import OggCES.CubicTwistInteriorOrders
import OggCES.CubicDilatedPoint

/-! # Twist norms at the order-three elliptic points of the coarse modular curve -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IsDedekindDomain UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
  CubicCharacter IntegralFourier FourierDivisor LargePrime
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

private theorem coordinate_zero_of_triple_scale (z : ℍ) {m : ℤ} (pos : 0 < m)
    (three : (3:ℤ) ∣ m) (idx : m ∣ (jIndex z : ℤ)) : analyticJ z = 0 ∧ m = 3 := by
  have zero : analyticJ z = 0 := by
    by_contra ne
    have dvd := three.trans idx
    unfold jIndex at dvd
    rw [if_neg ne] at dvd
    split_ifs at dvd <;> norm_num at dvd
  have bound : m ∣ (3:ℤ) := by simpa [jIndex,zero] using idx
  exact ⟨zero,le_antisymm (Int.le_of_dvd (by decide) bound) (Int.le_of_dvd pos three)⟩

/-- At every noncuspidal closed point, the coarse orders of a function with
triple interior orders and of its r-fold twist norm agree modulo three.
At a threefold ramification point the analytic difference is divisible by nine. -/
theorem quotient_twist_open {r M : ℕ} [Fact r.Prime] (mp : 0 < M) (bad : r ∣ M) (away : r ≠ 3)
    (f : Functions (r*M)) (inside : InteriorMultiple 3 f) :
    Allowed (openDivisor (Nat.mul_pos (Fact.out : r.Prime).pos mp).ne') 3 (f-normTwist mp Fact.out f) := by
  let hr := (Fact.out : r.Prime).pos
  let np := Nat.mul_pos hr mp
  let w := normTwist mp (Fact.out : r.Prime) f
  let h := f-w
  apply (openDivisor_multiple_iff np.ne' h 3).mpr
  intro v
  change (3:ℤ) ∣ -log (v.valuation (field ℚ (r*M) np.ne') (functionHom np.ne' h.toMul.val))
  obtain ⟨z,m,pos,_,scale⟩ := OpenPlace.closed_point_lift np v
  have at_place :
      -log (towerValuation z (fieldEmbedding (r*M) h.toMul.val)) =
        m * -log (v.valuation (field ℚ (r*M) np.ne') (functionHom np.ne' h.toMul.val)) := by
    change -log (towerValuation z (rationalFixedEmbedding (r*M) h.toMul.val).val) = _
    rw [towerValuation_rational np,scale]
  by_cases three : (3:ℤ) ∣ m
  · obtain ⟨_,_,_,jz⟩ := dilated_index_multiple np np (r:=1) one_pos (by simp) v z m pos scale
    have idp : dilatePoint 1 one_pos z = z := by apply UpperHalfPlane.ext; simp [dilatePoint]
    rw [idp] at jz
    obtain ⟨first,rfl⟩ := coordinate_zero_of_triple_scale z pos three jz
    obtain ⟨_,_,_,jN⟩ := dilated_index_multiple (M:=1) one_pos np np (by simp) v z 3 pos scale
    have last := (coordinate_zero_of_triple_scale _ pos (dvd_refl (3:ℤ)) jN).1
    obtain ⟨g,fixed,tr⟩ := gamma0_stabilizer_at_common_zero np z first last
    obtain ⟨cu,ne⟩ := elliptic_branch_ratio away (dvd_mul_right r M) g tr
    let e := branchOrder hr z f
    have rot (j : ZMod r) : e j = e (j*(g.val 1 1 : ZMod r)^2) :=
      congrArg (fun x ↦ -log x) (twist_branch_valuation_orbit bad g z fixed f j)
    have sum := nine_dvd_branch_sum _ cu ne e (branch_order_multiple hr z f inside) rot
    have nine : (9:ℤ) ∣ -log (towerValuation z (fieldEmbedding (r*M) h.toMul.val)) := by
      rw [show h = f-normTwist mp Fact.out f from rfl,interior_order_sub,norm_twist_order mp bad,← branch_order_zero hr z f]
      change (9:ℤ) ∣ e 0 - ∑ j, e j
      simpa only [neg_sub] using (dvd_neg.mpr sum : (9:ℤ) ∣ -((∑ j, e j) - e 0))
    rw [at_place] at nine
    obtain ⟨k,hk⟩ := nine
    exact ⟨k,by linarith only [hk]⟩
  · have multiple : (3:ℤ) ∣ -log (towerValuation z (fieldEmbedding (r*M) h.toMul.val)) := by
      rw [show h = f-w from rfl,interior_order_sub]
      exact dvd_sub (inside z) (norm_twist_interior mp bad f inside z)
    rw [at_place] at multiple
    exact ((by norm_num : Prime (3:ℤ)).dvd_mul.mp multiple).resolve_left three

end OggCES.J0.CubicDescent

