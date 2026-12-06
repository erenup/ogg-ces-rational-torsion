import OggCES.HeckeGermBranches

/-! Enumeration of the distinct meromorphic embeddings at a good prime. -/

section
noncomputable section

namespace OggCES.J0.HeckeBranches

open Function Filter UpperHalfPlane Polynomial ComplexFourier FourierBaseChange
open scoped MatrixGroups Topology Manifold Polynomial

variable {N : ℕ} (hn : 0 < N) (z : ℍ)

section Relative

variable {r : ℕ} [Fact r.Prime] (cop : r.Coprime N)

local notation "hb" => (level_pos r hn)
local notation "dvd" => (dvd_mul_left N r)

set_option maxHeartbeats 900000 in
theorem restrict_branch (a : GoodHecke.group N) :
    (rational hb z a.val).comp (Forgetful.inclusion hn.ne' (hb).ne' dvd) = rational hn z 1 := by
  apply field_ext hn
  · have e : Forgetful.inclusion hn.ne' (hb).ne' dvd (first hn) = first hb :=
      RingHom.congr_fun (Forgetful.polynomial_compat hn.ne' (hb).ne' dvd) X
    apply Subtype.ext
    rw [RingHom.comp_apply,e,first_germ,first_germ]
  · have e : Forgetful.inclusion hn.ne' (hb).ne' dvd (second hn) =
        ⟨_,JFourier.intermediate_j_mem _ (hb).ne' hn.ne' dvd⟩ := rfl
    apply Subtype.ext
    rw [RingHom.comp_apply,e,intermediate_germ hb z a.val hn dvd,second_germ]
    apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z : ℂ)) ℂ))
    funext w
    rw [one_smul]
    exact analyticJ_dilate_invariant hn a.property _

def branch (s : Option (ZMod r)) := rational hb z (GoodHecke.representative cop s).val

theorem branch_injective : Injective (branch hn z cop) := by
  intro i j e
  let a := GoodHecke.representative cop i
  let b := GoodHecke.representative cop j
  have val := congrArg (fun f : GlobalTate.field ℚ (r*N) (hb).ne' →+* DiscCenter.germs (z:ℂ) ↦ (f (second hb)).val) e
  change (rational hb z a.val (second hb)).val = (rational hb z b.val (second hb)).val at val
  rw [second_germ,second_germ] at val
  have holo (u : GoodHecke.group N) : MDiff (fun w : ℍ ↦ analyticJ (dilatePoint (r*N) hb (u.val • w))) :=
    (analyticJ_holomorphic.comp (dilate_mdifferentiable _ hb)).comp
      (mdifferentiable_smul (g := u.val) (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ u.val).det : ℝ); simp))
  have eq := analytic_unique z (holo a) (holo b) (Germ.coe_eq.mp val)
  have c : (QuotientGroup.mk a.val⁻¹ : GammaZeroCosets (r*N)) = QuotientGroup.mk b.val⁻¹ := by
    apply analyticJBranch_injective hb
    funext w
    simpa only [analyticJBranch_mk,inv_inv] using congrFun eq w
  apply (GoodHecke.representatives cop).injective
  change (QuotientGroup.mk a⁻¹ : GoodHecke.cosets N r) = QuotientGroup.mk b⁻¹
  have ca := QuotientGroup.eq.mp c
  have cm : a.val * b.val⁻¹ ∈ CongruenceSubgroup.Gamma0 (r*N) := by rwa [inv_inv] at ca
  apply QuotientGroup.eq.mpr
  rw [inv_inv]
  exact cm

end Relative

end OggCES.J0.HeckeBranches
