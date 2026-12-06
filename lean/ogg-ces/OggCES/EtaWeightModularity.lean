import OggCES.EtaWeightExpansion
import OggCES.ContinuationModularity
import OggCES.LaurentGermCDT

/-! Finite-index weak modularity at the actual weight of the nonvanishing
eta factor, including meromorphic germs in every cusp parameter. -/

section
noncomputable section
namespace ModularForm

open UpperHalfPlane
open scoped MatrixGroups

/-- Integer powers multiply the weight of the slash action for determinant one. -/
theorem zpow_slash_SL2 (n k : ℤ) (A : SL(2, ℤ)) (f : ℍ → ℂ) :
    (f ^ n) ∣[n * k] A = (f ∣[k] A) ^ n := by
  ext τ : 1
  change ((f ^ n) ∣[n * k] A) τ = ((f ∣[k] A) τ) ^ n
  rw [SL_slash_apply, SL_slash_apply, mul_zpow, ← zpow_mul]
  rw [show -(n * k) = -k * n by ring]
  rfl

/-- Natural powers multiply the weight of the same slash action. -/
theorem pow_slash_SL2 (n : ℕ) (k : ℤ) (A : SL(2, ℤ)) (f : ℍ → ℂ) :
    (f ^ n) ∣[(n : ℤ) * k] A = (f ∣[k] A) ^ n := by
  simpa only [zpow_natCast] using zpow_slash_SL2 (n : ℤ) k A f

end ModularForm

namespace OggCES.J0.EtaWeight
open UpperHalfPlane Function Filter ModularForm TraceCongruence AlgebraicContinuation Polynomial
open scoped Topology Manifold MatrixGroups Polynomial

def signs (d : ℕ) : ℤ := if d = 1 then 1 else -1
def ratio := etaProduct 2 (fun d ↦ 24 * signs d)

private theorem signs_sum : ∑ d ∈ (2:ℕ).divisors, signs d = 0 := by
  simp [show (2:ℕ).divisors = {1,2} by decide,signs]

theorem weight_twelve : (factor 1)^12 = ratio * discriminant := by
  ext z
  change factor 1 z ^ (12:ℕ) = ratio z * discriminant z
  rw [factor_value]
  simp only [ratio,etaProduct,show (2:ℕ).divisors = {1,2} by decide,signs]
  simp [discriminant,mul_pow,← pow_mul]
  ring

private theorem ratio_fixed (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 2) :
    ratio ∣[(0:ℤ)] g = ratio := by
  ext z
  simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one]
  apply etaProduct_invariant
  · rw [← Finset.mul_sum,signs_sum,mul_zero]
  · exact fun _ ↦ dvd_mul_right _ _
  · exact hg

theorem twelve_fixed (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 2) :
    ((factor 1) ∣[(1:ℤ)] g)^12 = (factor 1)^12 := by
  rw [← pow_slash_SL2,weight_twelve]
  change (ratio * discriminant) ∣[(0:ℤ)+12] g = ratio * discriminant
  rw [mul_slash_SL2,ratio_fixed g hg,
    SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant g]

theorem finite_index :
    ∃ H : Subgroup SL(2,ℤ), H.FiniteIndex ∧ ∀ g ∈ H, (factor 1) ∣[(1:ℤ)] g = factor 1 := by
  classical
  let G := CongruenceSubgroup.Gamma0 2
  let act : MulAction G holFunctions := {
    smul g f := ⟨f.val ∣[(1:ℤ)] (g.val⁻¹),f.property.slash 1 _⟩
    one_smul f := Subtype.ext (by change _ ∣[(1:ℤ)] ((1 : SL(2,ℤ))⁻¹) = _; simp)
    mul_smul g h f := Subtype.ext (by change _ ∣[(1:ℤ)] (g.val*h.val)⁻¹ = (_ ∣[(1:ℤ)] h.val⁻¹) ∣[(1:ℤ)] g.val⁻¹; rw [mul_inv_rev,SlashAction.slash_mul]) }
  let v : holFunctions := ⟨factor 1,holomorphic 1⟩
  let J := MulAction.stabilizer G v
  let p : holFunctions[X] := X^12 - C (v^12)
  have nz : p ≠ 0 := (monic_X_pow_sub_C _ (by decide : (12:ℕ) ≠ 0)).ne_zero
  have fin : (MulAction.orbit G v).Finite := by
    apply p.roots.toFinset.finite_toSet.subset
    rintro _ ⟨g,rfl⟩
    apply Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ?_)
    change (X^12 - C (v^12)).eval (g • v) = 0
    rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    exact Subtype.ext (twelve_fixed g.val⁻¹ (G.inv_mem g.property))
  have fi : J.FiniteIndex := by
    apply Subgroup.finiteIndex_iff.mpr
    rw [MulAction.index_stabilizer]
    exact ((Set.ncard_pos fin).mpr ⟨v,MulAction.mem_orbit_self v⟩).ne'
  refine ⟨J.map G.subtype,?_,?_⟩
  · rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.finiteIndex_iff.mp fi) (Subgroup.finiteIndex_iff.mp inferInstance)
  · rintro _ ⟨g,hg,rfl⟩
    have e : g⁻¹ • v = v := J.inv_mem hg
    have h' := congrArg Subtype.val e
    change (factor 1) ∣[(1:ℤ)] ((g.val⁻¹)⁻¹) = factor 1 at h'
    simpa using h'

private theorem twelve_cusps (g : SL(2,ℤ)) :
    ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (((factor 1)^12) ∣[(12:ℤ)] g) := by
  obtain ⟨s,hs,per⟩ := exists_periodic_slash (Γ := CongruenceSubgroup.Gamma0 2) inferInstance ratio_fixed g
  let w := 2*s
  have hw : 0 < w := by dsimp [w]; omega
  have hper : Periodic ((ratio ∣[(0:ℤ)] g) ∘ ofComplex) (w:ℝ) := by
    simpa [w] using per.nat_mul 2
  have hr : MeromorphicInParameter w (ratio ∣[(0:ℤ)] g) := by
    apply meromorphicInParameter_of_cuspFunction hw hper
    have mer := (etaProduct_order_at_cusp 2 w hw g signs signs_sum (by
      exact dvd_mul_of_dvd_left (by simp [w]) _)).1
    simpa only [SL_slash_def,neg_zero,zpow_zero,mul_one,ratio] using mer
  obtain ⟨R,hR,vR⟩ := hr
  have hg := PadicDisc.unit_integral hw
  refine ⟨w,hw,R * (id^w * PadicDisc.deltaUnit w),hR.mul ((analyticAt_id.pow w).mul hg.1).meromorphicAt,?_⟩
  rw [weight_twelve,show (12:ℤ) = 0 + 12 by decide,mul_slash_SL2,
    SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant g]
  intro z
  change _ * discriminant z = _ * (Periodic.qParam w z ^ w * PadicDisc.deltaUnit w _)
  rw [vR,PadicDisc.delta_value hw]

/-- The weight-one factor is weakly modular with a genuine finite-index
stabilizer and a meromorphic germ at every cusp. -/
theorem weak_one :
    ∃ (H : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ), H.FiniteIndex ∧
      (∀ g, 0 < w g) ∧ factor 1 ∈ weakForms H 1 w := by
  obtain ⟨H,hH,hf⟩ := finite_index
  have cusp (g : SL(2,ℤ)) : ∃ n : ℕ, 0 < n ∧ MeromorphicInParameter n ((factor 1) ∣[(1:ℤ)] g) := by
    obtain ⟨s,hs,per⟩ := exists_periodic_slash hH hf g
    obtain ⟨t,ht,mt⟩ := twelve_cusps g
    have hst := Nat.mul_pos ht hs
    apply Exists.intro (t*s)
    refine ⟨hst,meromorphicInParameter_root (n := 12) (by decide) hst ?_ ?_ ?_
      (mt.of_dvd hst (dvd_mul_right t s))⟩
    · intro z
      exact ((UpperHalfPlane.mdifferentiable_iff.mp ((holomorphic 1).slash 1 (g : GL (Fin 2) ℝ))).analyticAt
        (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicNFAt
    · intro z
      apply Eventually.of_forall
      intro y
      exact congrFun (pow_slash_SL2 12 1 g (factor 1)).symm (ofComplex y)
    · simpa using per.nat_mul t
  choose w hw pw using cusp
  exact ⟨H,w,hH,hw,holomorphic 1,hf,pw⟩

/-- The integral factor and its inverse have the stated weights for every
integer, on the same finite-index subgroup. -/
theorem weak (k : ℤ) :
    ∃ (H : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ), H.FiniteIndex ∧
      (∀ g, 0 < w g) ∧ factor k ∈ weakForms H k w := by
  obtain ⟨H,w,hH,hw,_,inv,mc⟩ := weak_one
  have eqn (g : SL(2,ℤ)) : (factor k) ∣[k] g = ((factor 1) ∣[(1:ℤ)] g)^k := by
    rw [factor_power k]
    simpa using zpow_slash_SL2 k 1 g (factor 1)
  refine ⟨H,w,hH,hw,holomorphic k,?_,?_⟩
  · intro g hg
    rw [eqn,inv g hg,← factor_power]
  · intro g
    obtain ⟨A,hA,r⟩ := mc g
    exact ⟨A^k,hA.zpow _,fun z ↦ by rw [eqn]; exact congrArg (·^k) (r z)⟩

end OggCES.J0.EtaWeight
