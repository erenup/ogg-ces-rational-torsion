import OggCES.DyadicEllipticInterior
import OggCES.DyadicEllipticBranchSum
import OggCES.CubicEllipticBranches
import OggCES.CubicTwistInteriorOrders

/-! # The twist quotient at the order-two elliptic points -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IsDedekindDomain UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
  CubicCharacter IntegralFourier FourierDivisor LargePrime CubicDescent
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- For r an odd prime with r² dividing the level, the quotient by the twist
norm has even coarse open orders whenever f has even orders on ℍ.
At an elliptic branch the analytic difference of orders is divisible by four. -/
theorem quotient_twist_open {r M : ℕ} [Fact r.Prime] (mp : 0 < M) (bad : r ∣ M) (odd : r ≠ 2)
    (f : Functions (r*M)) (inside : InteriorMultiple 2 f) :
    Allowed (openDivisor (Nat.mul_pos (Fact.out : r.Prime).pos mp).ne') 2 (f-normTwist mp Fact.out f) := by
  let hr := (Fact.out : r.Prime).pos
  let np := Nat.mul_pos hr mp
  let h := f-normTwist mp (Fact.out : r.Prime) f
  apply (openDivisor_multiple_iff np.ne' h 2).mpr
  intro v
  change (2:ℤ) ∣ -log (v.valuation (field ℚ (r*M) np.ne') (functionHom np.ne' h.toMul.val))
  obtain ⟨z,m,pos,_,scale⟩ := OpenPlace.closed_point_lift np v
  have at_place :
      -log (towerValuation z (fieldEmbedding (r*M) h.toMul.val)) =
        m * -log (v.valuation (field ℚ (r*M) np.ne') (functionHom np.ne' h.toMul.val)) := by
    change -log (towerValuation z (rationalFixedEmbedding (r*M) h.toMul.val).val) = _
    rw [towerValuation_rational np,scale]
  by_cases even : (2:ℤ) ∣ m
  · obtain ⟨rfl,first,last⟩ := coordinates_of_even_scale np v z m pos scale even
    obtain ⟨g,fixed,sq⟩ := stabilizer_at_common_1728 np z first last
    have sqr : (g.val 1 1 : ZMod r)^2 = -1 := by
      simpa only [map_pow,map_neg,map_one,map_intCast] using
        congrArg (ZMod.castHom (dvd_mul_right r M) (ZMod r)) sq
    let e := branchOrder hr z f
    have rot (j : ZMod r) : e j = e (-j) := by
      have eqn : e j = e (j*(g.val 1 1 : ZMod r)^2) :=
        congrArg (fun x ↦ -log x) (twist_branch_valuation_orbit bad g z fixed f j)
      simpa only [sqr,mul_neg_one] using eqn
    have sum := four_dvd_branch_sum odd e (branch_order_multiple hr z f inside) rot
    have four : (4:ℤ) ∣ -log (towerValuation z (fieldEmbedding (r*M) h.toMul.val)) := by
      rw [show h = f-normTwist mp Fact.out f from rfl,interior_order_sub,norm_twist_order mp bad,← branch_order_zero hr z f]
      change (4:ℤ) ∣ e 0 - ∑ j, e j
      simpa only [neg_sub] using (dvd_neg.mpr sum : (4:ℤ) ∣ -((∑ j, e j) - e 0))
    rw [at_place] at four
    obtain ⟨k,hk⟩ := four
    exact ⟨k,by linarith only [hk]⟩
  · have order : (2:ℤ) ∣ -log (towerValuation z (fieldEmbedding (r*M) h.toMul.val)) := by
      rw [show h = f-normTwist mp Fact.out f from rfl,interior_order_sub]
      exact dvd_sub (inside z) (norm_twist_interior mp bad f inside z)
    rw [at_place] at order
    exact ((by norm_num : Prime (2:ℤ)).dvd_mul.mp order).resolve_left even

end OggCES.J0.DyadicCharacter
