import OggCES.JRamification
import OggCES.ComplexFourierRoots
import OggCES.ComplexPlanePoints

/-! At a complex lift of a finite rational point of the j-line the germ
of its irreducible polynomial has order 1, 2, or 3. -/

section
noncomputable section
namespace OggCES.J0.ComplexFourier
open Function Filter Polynomial UpperHalfPlane WithZero GlobalTate
open scoped MatrixGroups Polynomial Topology
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

def interiorValuation {N : ℕ} (hn : 0 < N) (z : ℍ) :=
  (DiscCenter.germValuation (z:ℂ)).comap (rationalRealization hn z)

theorem interior_bounded {N : ℕ} (hn : 0 < N) (z : ℍ) (a : affineRing ℚ N hn.ne') :
    interiorValuation hn z (algebraMap (affineRing ℚ N hn.ne') (field ℚ N hn.ne') a) ≤ 1 := by
  have hol := (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  exact DiscCenter.normalization_bounded_of_analytic_coordinate _ _ hol _ (rationalRealization_X hn z) a

theorem polynomial_order_j {N : ℕ} (hn : 0 < N) (P : ℚ[X]) (nz : P ≠ 0) (sep : P.Separable)
    (z : ℍ) (root : aeval (analyticJ z) P = 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 3 ∧ interiorValuation hn z (polynomialBase ℚ N hn.ne' P) = exp (-(k:ℤ)) := by
  classical
  let J := analyticJ ∘ ofComplex
  let a := analyticJ z
  let Q := P.map (algebraMap ℚ ℂ)
  have Jz : J (z:ℂ) = a := by simp [J,a]
  have hol : AnalyticAt ℂ J (z:ℂ) := (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have nQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr nz
  have rt : Q.IsRoot a := by simpa [Q,a,Polynomial.IsRoot.def,Polynomial.eval_map,Polynomial.aeval_def] using root
  have mQ : Q.rootMultiplicity a = 1 :=
    Nat.le_antisymm (rootMultiplicity_le_one_of_separable (sep.map) a) ((rootMultiplicity_pos nQ).mpr rt)
  obtain ⟨B,hB,nb⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nQ a
  rw [mQ,pow_one] at hB
  let k := analyticOrderNatAt (fun w : ℂ ↦ J w - a) (z:ℂ)
  have size : 0 < k ∧ k ≤ 3 := by
    have e : k = (if analyticJ z = 0 then 3 else if analyticJ z = 1728 then 2 else 1) :=
      analyticJ_local_multiplicity z
    rw [e]
    split_ifs <;> decide
  have hz : analyticOrderAt (fun w ↦ J w-a) (z:ℂ) ≠ ⊤ := by
    intro e
    have : k=0 := by simp [k,analyticOrderNatAt,e]
    omega
  have ha : AnalyticAt ℂ (fun w ↦ J w-a) (z:ℂ) := hol.sub analyticAt_const
  have ok : meromorphicOrderAt (fun w ↦ J w-a) (z:ℂ) = (k:ℤ) := by
    rw [ha.meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt hz]
    simp [k]
  have bn : B.eval a ≠ 0 := fun e ↦ nb (Polynomial.dvd_iff_isRoot.mpr e)
  have bh := ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) B) _ (Set.mem_univ _)).comp hol
  have bo : meromorphicOrderAt ((fun y ↦ B.eval y) ∘ J) (z:ℂ) = 0 := by
    rw [bh.meromorphicOrderAt_eq,bh.analyticOrderAt_eq_zero.mpr (by simpa only [comp_apply,Jz] using bn)]
    rfl
  refine ⟨k,size.1,size.2,?_⟩
  let ρ := (rationalRealization hn z).comp (rationalBase ℚ N hn.ne')
  change DiscCenter.expNegOrder (DiscCenter.germOrder (z:ℂ) (ρ (algebraMap ℚ[X] (RatFunc ℚ) P)).val) = _
  rw [DiscCenter.polynomial_germ_of_coordinate ρ J (rationalRealization_X hn z)]
  change DiscCenter.expNegOrder (meromorphicOrderAt (fun q ↦ aeval (J q) P) (z:ℂ)) = _
  have expr : (fun q ↦ aeval (J q) P) = (fun w ↦ J w-a) * ((fun y ↦ B.eval y) ∘ J) := by
    funext w
    have e := congrArg (Polynomial.eval (J w)) hB
    simpa [Q,Polynomial.eval_map,Polynomial.aeval_def] using e
  rw [expr,meromorphicOrderAt_mul ha.meromorphicAt bh.meromorphicAt,ok,bo,add_zero]
  rfl

end OggCES.J0.ComplexFourier
