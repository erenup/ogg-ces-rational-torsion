import OggCES.InteriorPolynomialOrder

/-! # The exact order of a separable polynomial in the analytic j-coordinate -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Function Polynomial UpperHalfPlane WithZero GlobalTate ComplexFourier
open scoped Polynomial Topology
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

def jIndex (z : ℍ) : ℕ :=
  if analyticJ z = 0 then 3 else if analyticJ z = 1728 then 2 else 1

theorem interior_polynomial_order {N : ℕ} (np : 0 < N) (P : ℚ[X]) (nz : P ≠ 0)
    (sep : P.Separable) (z : ℍ) :
    -log (interiorValuation np z (polynomialBase ℚ N np.ne' P)) =
      if aeval (analyticJ z) P = 0 then (jIndex z : ℤ) else 0 := by
  classical
  let J := analyticJ ∘ ofComplex
  let a := analyticJ z
  let Q := P.map (algebraMap ℚ ℂ)
  have Jz : J (z:ℂ) = a := by simp [J,a]
  have hol : AnalyticAt ℂ J (z:ℂ) := (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  let ρ := (rationalRealization np z).comp (rationalBase ℚ N np.ne')
  change -log (DiscCenter.expNegOrder (DiscCenter.germOrder (z:ℂ)
    (ρ (algebraMap ℚ[X] (RatFunc ℚ) P)).val)) = _
  rw [DiscCenter.polynomial_germ_of_coordinate ρ J (rationalRealization_X np z)]
  change -log (DiscCenter.expNegOrder (meromorphicOrderAt (fun w ↦ aeval (J w) P) (z:ℂ))) = _
  split_ifs with root
  · have nQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr nz
    have rt : Q.IsRoot a := by simpa [Q,a,Polynomial.IsRoot.def,Polynomial.eval_map,Polynomial.aeval_def] using root
    have mQ : Q.rootMultiplicity a = 1 :=
      Nat.le_antisymm (rootMultiplicity_le_one_of_separable sep.map a) ((rootMultiplicity_pos nQ).mpr rt)
    obtain ⟨B,hB,nb⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nQ a
    rw [mQ,pow_one] at hB
    have index : analyticOrderNatAt (fun w ↦ J w-a) (z:ℂ) = jIndex z := analyticJ_local_multiplicity z
    have pos : 0 < jIndex z := by unfold jIndex; split_ifs <;> decide
    have finite : analyticOrderAt (fun w ↦ J w-a) (z:ℂ) ≠ ⊤ := by
      intro top
      simp [analyticOrderNatAt,top] at index
      omega
    have ha : AnalyticAt ℂ (fun w ↦ J w-a) (z:ℂ) := hol.sub analyticAt_const
    have hloc : meromorphicOrderAt (fun w ↦ J w-a) (z:ℂ) = (jIndex z : ℤ) := by
      rw [ha.meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt finite,index]
      simp
    have bn : B.eval a ≠ 0 := fun e ↦ nb (Polynomial.dvd_iff_isRoot.mpr e)
    have bh := ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) B) _ (Set.mem_univ _)).comp hol
    have bo : meromorphicOrderAt ((fun y ↦ B.eval y) ∘ J) (z:ℂ) = 0 := by
      rw [bh.meromorphicOrderAt_eq,bh.analyticOrderAt_eq_zero.mpr (by simpa only [comp_apply,Jz] using bn)]
      rfl
    have expr : (fun w ↦ aeval (J w) P) = (fun w ↦ J w-a) * ((fun y ↦ B.eval y) ∘ J) := by
      funext w
      simpa [Q,Polynomial.eval_map,Polynomial.aeval_def] using congrArg (Polynomial.eval (J w)) hB
    rw [expr,meromorphicOrderAt_mul ha.meromorphicAt bh.meromorphicAt,hloc,bo,add_zero]
    change -log (exp (-(jIndex z : ℤ))) = _
    rw [log_exp,neg_neg]
  · have bh := ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q) _ (Set.mem_univ _)).comp hol
    have same : (fun w ↦ aeval (J w) P) = (fun y ↦ Q.eval y) ∘ J := by
      funext w
      simp [Q,Polynomial.eval_map,Polynomial.aeval_def]
    have nonzero : Q.eval (J (z:ℂ)) ≠ 0 := by
      simpa [Q,Jz,a,Polynomial.eval_map,Polynomial.aeval_def] using root
    rw [same,bh.meromorphicOrderAt_eq,bh.analyticOrderAt_eq_zero.mpr nonzero]
    rfl

end OggCES.J0.CubicDescent
