module

public import OggCES.OrbitReciprocity
public import OggCES.TraceCongruence

/-! Finite orbit equations for a weakly holomorphic modular function on an
arbitrary finite-index subgroup. The subgroup may be noncongruence. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.WeakOrbit

open Polynomial UpperHalfPlane ModularForm TraceCongruence Filter Function
open scoped Topology MatrixGroups Manifold

theorem cusp_meromorphic {h : ℕ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MeromorphicInParameter h f) : MeromorphicAt (cuspFunction (h : ℝ) f) 0 := by
  obtain ⟨H,hm,he⟩ := hf
  apply (MeromorphicAt.meromorphicAt_congr (g := H) ?_).mpr hm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q nq hq
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one (by exact_mod_cast hh : 0 < (h:ℝ))
    (mem_ball_zero_iff.mp hq) (show q ≠ 0 from nq)
  simp only [cuspFunction,Periodic.cuspFunction_eq_of_ne_zero _ _ (show q ≠ 0 from nq),comp_apply,he,
    ofComplex_apply_of_im_pos pos,Periodic.qParam_right_inv (by exact_mod_cast hh.ne' : (h:ℝ) ≠ 0) (show q ≠ 0 from nq)]

/-- Actual slash translates indexed by the finite left-coset space. -/
def branch (Γ : Subgroup SL(2,ℤ)) (f : ℍ → ℂ) (a : SL(2,ℤ) ⧸ Γ) (z : ℍ) : ℂ :=
  f (a.out⁻¹ • z)

theorem branch_mk {Γ : Subgroup SL(2,ℤ)} {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g = f) (a : SL(2,ℤ)) (z : ℍ) :
    branch Γ f (QuotientGroup.mk a) z = f (a⁻¹ • z) := by
  obtain ⟨h,e⟩ := QuotientGroup.mk_out_eq_mul Γ a
  rw [branch,e,mul_inv_rev,mul_smul]
  simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using
    congrFun (inv _ (Γ.inv_mem h.property)) (a⁻¹ • z)

private theorem branch_transform {Γ : Subgroup SL(2,ℤ)} {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g = f) (a : SL(2,ℤ) ⧸ Γ) (g : SL(2,ℤ)) (z : ℍ) :
    branch Γ f a (g • z) = branch Γ f (g⁻¹ • a) z := by
  induction a using QuotientGroup.induction_on with
  | _ a =>
    change branch Γ f (QuotientGroup.mk a) (g • z) = branch Γ f (QuotientGroup.mk (g⁻¹*a)) z
    simp only [branch_mk inv,mul_inv_rev,inv_inv,mul_smul]

/-- The equation specializes at every point to the product over the entire
SL₂(ℤ)-orbit, with multiplicities if the specified group is smaller than the stabilizer. -/
theorem analytic_orbit_equation {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex]
    {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) :
    letI := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
    ∃ P : ℂ[X][X], P.Monic ∧ ∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
      ∏ a : SL(2,ℤ) ⧸ Γ, (X - C (branch Γ f a z)) := by
  classical
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  obtain ⟨hol,inv,mer⟩ := hf
  let W := ∏ a : SL(2,ℤ) ⧸ Γ, w a.out⁻¹
  have hW : 0 < W := Finset.prod_pos fun a _ ↦ hw a.out⁻¹
  let b (a : SL(2,ℤ) ⧸ Γ) : cuspRing W := ⟨branch Γ f a,by
    have e : branch Γ f a = f ∣[(0:ℤ)] a.out⁻¹ := by ext z; simp [branch,SL_slash_apply]
    rw [e]
    exact ⟨hol.slash 0 _,cusp_meromorphic hW ((mer _).of_dvd hW
      (Finset.dvd_prod_of_mem (fun a : SL(2,ℤ) ⧸ Γ ↦ w a.out⁻¹) (Finset.mem_univ a)))⟩⟩
  let Q : (cuspRing W)[X] := ∏ a : SL(2,ℤ) ⧸ Γ, (X - C (b a))
  have ev (z : ℍ) : (Q.map (cuspRing W).subtype).map (Pi.evalRingHom _ z) =
      ∏ a : SL(2,ℤ) ⧸ Γ, (X - C (branch Γ f a z)) := by simp [Q,b,Polynomial.map_prod]
  have fixed (g : SL(2,ℤ)) (z : ℍ) : (Q.map (cuspRing W).subtype).map (Pi.evalRingHom _ (g • z)) =
      (Q.map (cuspRing W).subtype).map (Pi.evalRingHom _ z) := by
    rw [ev,ev]
    simp_rw [branch_transform inv]
    exact Equiv.prod_comp (MulAction.toPerm g⁻¹ : Equiv.Perm (SL(2,ℤ) ⧸ Γ))
      (fun a ↦ (X - C (branch Γ f a z) : ℂ[X]))
  obtain ⟨P,ep⟩ := liftInvariantPolynomial hW Q fixed
  have mon : (Q.map (cuspRing W).subtype).Monic :=
    (Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)).map _
  rw [← ep] at mon
  have inj : Injective evalAtJ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro T ht
    by_contra hT
    obtain ⟨z,hz⟩ := exists_polynomial_analyticJ_ne_zero hT
    exact hz (congrFun ht z)
  refine ⟨P,Polynomial.monic_of_injective inj mon,fun z ↦ ?_⟩
  rw [← ev,← ep,Polynomial.map_map]
  rfl

end OggCES.J0.WeakOrbit
