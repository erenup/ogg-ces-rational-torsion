import OggCES.CuspRamification
import Mathlib.Algebra.Polynomial.Lifts

/-! # The complex modular equation for the classical pair j(z), j(Nz) -/

section
noncomputable section

namespace OggCES.J0

open Polynomial Function Filter UpperHalfPlane
open scoped MatrixGroups Manifold Topology

/-- Holomorphic functions on the upper half plane meromorphic in the
indicated cusp coordinate. No periodicity is required in this ring. -/
def cuspRing (n : ℕ) : Subring (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ MeromorphicAt (cuspFunction n f) 0}
  zero_mem' := ⟨mdifferentiable_const,by
    apply (MeromorphicAt.meromorphicAt_congr (g := fun _ ↦ (0:ℂ)) _).mpr (MeromorphicAt.const _ _)
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ (show q ≠ 0 from hq)]
    rfl⟩
  one_mem' := ⟨mdifferentiable_const,by
    apply (MeromorphicAt.meromorphicAt_congr (g := fun _ ↦ (1:ℂ)) _).mpr (MeromorphicAt.const _ _)
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ (show q ≠ 0 from hq)]
    rfl⟩
  add_mem' := fun {f h} hf hh ↦ ⟨hf.1.add hh.1,by
    apply (MeromorphicAt.meromorphicAt_congr _).mpr (hf.2.add hh.2)
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ (show q ≠ 0 from hq)]⟩
  mul_mem' := fun {f h} hf hh ↦ ⟨hf.1.mul hh.1,by
    apply (MeromorphicAt.meromorphicAt_congr _).mpr (hf.2.mul hh.2)
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ (show q ≠ 0 from hq)]⟩
  neg_mem' := fun {f} hf ↦ ⟨hf.1.neg,by
    apply (MeromorphicAt.meromorphicAt_congr _).mpr hf.2.neg
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ (show q ≠ 0 from hq)]⟩

abbrev GammaZeroCosets (N : ℕ) := SL(2,ℤ) ⧸ CongruenceSubgroup.Gamma0 N

local instance (N : ℕ) [NeZero N] : Fintype (GammaZeroCosets N) :=
  Subgroup.fintypeQuotientOfFiniteIndex

/-- Conjugates of j(Nz) parametrised by left cosets of Γ₀(N). -/
def analyticJBranch {N : ℕ} (hn : 0 < N) (a : GammaZeroCosets N) (z : ℍ) : ℂ :=
  analyticJ (dilatePoint N hn (a.out⁻¹ • z))

theorem analyticJBranch_mk {N : ℕ} (hn : 0 < N) (g : SL(2,ℤ)) (z : ℍ) :
    analyticJBranch hn (QuotientGroup.mk g) z = analyticJ (dilatePoint N hn (g⁻¹ • z)) := by
  obtain ⟨h,e⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma0 N) g
  change analyticJ (dilatePoint N hn ((QuotientGroup.mk g : GammaZeroCosets N).out⁻¹ • z)) = _
  rw [e,mul_inv_rev,mul_smul]
  exact analyticJ_dilate_invariant hn (Subgroup.inv_mem _ h.property) _

theorem analyticJBranch_transform {N : ℕ} (hn : 0 < N) (a : GammaZeroCosets N) (g : SL(2,ℤ)) (z : ℍ) :
    analyticJBranch hn a (g • z) = analyticJBranch hn (g⁻¹ • a) z := by
  induction a using QuotientGroup.induction_on with
  | _ a =>
    change analyticJBranch hn (QuotientGroup.mk a) (g • z) = analyticJBranch hn (QuotientGroup.mk (g⁻¹*a)) z
    simp only [analyticJBranch_mk,mul_inv_rev,inv_inv,mul_smul]

theorem analyticJBranch_injective {N : ℕ} (hn : 0 < N) : Injective (analyticJBranch hn) := by
  intro a b h
  induction a using QuotientGroup.induction_on with
  | _ a =>
    induction b using QuotientGroup.induction_on with
    | _ b =>
      apply QuotientGroup.eq.mpr
      apply (analyticJ_pair_stabilizer N hn (a⁻¹*b)).mp
      intro z
      refine Prod.ext (analyticJ_invariant _ _) ?_
      have hz := congrFun h (b • z)
      simpa only [analyticJBranch_mk,inv_smul_smul,mul_smul] using hz

private theorem polynomial_periodic_of_translation {f : ℍ → ℂ} {h : ℝ} (hf : ∀ τ : ℍ, f (h +ᵥ τ) = f τ) :
    Periodic (f ∘ ofComplex) h := by
  intro w
  by_cases hw : 0 < w.im
  · have hwh : 0 < (w + h).im := by simp [hw]
    simp only [comp_apply, ofComplex_apply_of_im_pos hwh, ofComplex_apply_of_im_pos hw]
    convert hf ⟨w, hw⟩ using 2
    ext
    simp [add_comm]
  · have : (w + h).im ≤ 0 := by simpa using not_lt.mp hw
    simp [comp_apply, ofComplex_apply_of_im_nonpos this,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

theorem dilate_mdifferentiable (n : ℕ) (hn : 0 < n) : MDiff (dilatePoint n hn) := by
  intro z
  have h : MDiffAt (fun w : ℍ ↦ (n:ℂ)*(w:ℂ)) z := mdifferentiableAt_const.mul (mdifferentiable_coe z)
  have hz : 0 < ((n:ℂ)*(z:ℂ)).im := (dilatePoint n hn z).im_pos
  have hd := (mdifferentiableAt_ofComplex hz).comp z h
  have eq : dilatePoint n hn = ofComplex ∘ (fun w : ℍ ↦ (n : ℂ) * (w : ℂ)) := by
    funext w
    exact (ofComplex_apply (dilatePoint n hn w)).symm
  rw [eq]
  exact hd

def branchInRing {N : ℕ} (hn : 0 < N) (a : GammaZeroCosets N) : cuspRing N :=
  ⟨analyticJBranch hn a, (analyticJ_holomorphic.comp (dilate_mdifferentiable N hn)).comp
    (mdifferentiable_smul (g := (a.out⁻¹ : SL(2,ℤ))) (by
      change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ _).det : ℝ)
      rw [Matrix.SpecialLinearGroup.det_mapGL]
      exact zero_lt_one)),
    (analyticJ_dilate_cusp N N hn hn a.out⁻¹ (dvd_mul_right ..)).1⟩

def evalAtJ : ℂ[X] →+* (ℍ → ℂ) := RingHom.pi fun z ↦ Polynomial.evalRingHom (analyticJ z)

private theorem evalAtJ_injective : Injective evalAtJ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P h
  by_contra hp
  obtain ⟨z,hz⟩ := exists_polynomial_analyticJ_ne_zero hp
  exact hz (congrFun h z)

theorem liftInvariantPolynomial {N : ℕ} (hn : 0 < N) (P : (cuspRing N)[X])
    (inv : ∀ (g : SL(2,ℤ)) (z : ℍ),
      (P.map (cuspRing N).subtype).map (Pi.evalRingHom _ (g • z)) =
      (P.map (cuspRing N).subtype).map (Pi.evalRingHom _ z)) :
    ∃ Φ : ℂ[X][X], Φ.map evalAtJ = P.map (cuspRing N).subtype := by
  let Q := P.map (cuspRing N).subtype
  have lift : Q ∈ Polynomial.lifts evalAtJ := by
    apply (Polynomial.lifts_iff_coeff_lifts Q).mpr
    intro i
    have good := (P.coeff i).property
    have hQ : Q.coeff i = (P.coeff i).val := by simp [Q]
    rw [hQ]
    have fixed (g : SL(2,ℤ)) (z : ℍ) : (P.coeff i).val (g • z) = (P.coeff i).val z := by
      have e : Q.map (Pi.evalRingHom _ (g • z)) = Q.map (Pi.evalRingHom _ z) := inv g z
      have hh := congrArg (fun p : ℂ[X] ↦ p.coeff i) e
      simpa only [coeff_map,hQ,Pi.evalRingHom_apply] using hh
    have per : Periodic ((P.coeff i).val ∘ ofComplex) 1 := polynomial_periodic_of_translation (fun z ↦ by
      rw [← modular_T_smul]
      exact fixed _ z)
    obtain ⟨R,hR⟩ := levelOne_function_polynomial good.1 fixed
      (meromorphicAt_cuspFunction_one_of_nat_width hn good.1 per good.2)
    exact ⟨R,funext (fun z ↦ (hR z).symm)⟩
  exact (Polynomial.lifts_iff_set_range Q).mp lift

/-- A monic bivariate polynomial over ℂ specializes to the complete orbit
product at every z. The individual holomorphic branch functions are distinct. -/
theorem exists_analyticModularPolynomial (N : ℕ) [NeZero N] :
    ∃ Φ : ℂ[X][X], Φ.Monic ∧ ∀ z : ℍ,
      Φ.map (Polynomial.evalRingHom (analyticJ z)) =
        ∏ a : GammaZeroCosets N, (X - C (analyticJBranch (Nat.pos_of_ne_zero (NeZero.ne N)) a z)) := by
  classical
  let hn := Nat.pos_of_ne_zero (NeZero.ne N)
  let S := cuspRing N
  let P : S[X] := ∏ a : GammaZeroCosets N, (X - C (branchInRing hn a))
  let Q : (ℍ → ℂ)[X] := P.map S.subtype
  have Qeval (z : ℍ) : Q.map (Pi.evalRingHom _ z) =
      ∏ a : GammaZeroCosets N, (X - C (analyticJBranch hn a z)) := by
    simp [Q,P,Polynomial.map_prod,branchInRing]
  have inv (g : SL(2,ℤ)) (z : ℍ) : Q.map (Pi.evalRingHom _ (g • z)) = Q.map (Pi.evalRingHom _ z) := by
    rw [Qeval,Qeval]
    simp_rw [analyticJBranch_transform]
    exact (Equiv.prod_comp (MulAction.toPerm g⁻¹ : Equiv.Perm (GammaZeroCosets N))
      (fun a ↦ (X - C (analyticJBranch hn a z) : ℂ[X])))
  obtain ⟨Φ,hΦ⟩ := liftInvariantPolynomial hn P inv
  change Φ.map evalAtJ = Q at hΦ
  have hm : Q.Monic := (Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)).map _
  refine ⟨Φ, ?_,fun z ↦ ?_⟩
  · rw [← hΦ] at hm
    exact Polynomial.monic_of_injective evalAtJ_injective hm
  · rw [← Qeval,← hΦ,Polynomial.map_map]
    rfl

end OggCES.J0
