import OggCES.DyadicEigenObstruction
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.FieldTheory.Fixed

/-! # Descent of an invariant square class to an eigenfunction

After Lemma C kills its factor set, the remaining cochain is an actual
one-cocycle. Hilbert 90 over the fixed field supplies the square factor. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
attribute [local instance] Units.mulDistribMulActionRight
open groupCohomology
variable {G L : Type*} [Group G] [Finite G] [Field L] [MulSemiringAction G L] [FaithfulSMul G L]

theorem hilbert90_of_faithful_action (f : G → Lˣ) (hf : IsMulCocycle₁ f) :
    ∃ k : Lˣ, ∀ g, g • k/k=f g := by
  let K := FixedPoints.subfield G L
  let E := FixedPoints.toAlgAutMulEquiv G L
  let F (σ : L ≃ₐ[K] L) := f (E.symm σ)
  have act (g : G) (u : Lˣ) : (E g) • u = g • u := Units.ext rfl
  have coc : IsMulCocycle₁ F := by
    intro σ τ
    obtain ⟨g,rfl⟩ := E.surjective σ
    obtain ⟨h,rfl⟩ := E.surjective τ
    change f (E.symm (E g*E h))=E g • f (E.symm (E h))*f (E.symm (E g))
    rw [← map_mul,E.symm_apply_apply,E.symm_apply_apply,E.symm_apply_apply,act]
    exact hf g h
  obtain ⟨k,hk⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units F coc
  exact ⟨k,fun g ↦ by simpa only [F,E.symm_apply_apply,act] using hk (E g)⟩

/-- The eigenfunction and square in Step 2 of D2. The character takes
values in the two-primary roots of unity. -/
theorem eigenfunction_times_square (B : Subgroup G) (i : Mu →* Lˣ) (inj : Function.Injective i)
    (sign : i muSign= -1) (fixed : ∀ (g : G) a, g • i a=i a)
    (detect : ∀ ω : FactorSet G Mu, (∃ t, (ω.pull B.subtype).IsPrimitive t) → ∃ t, ω.IsPrimitive t)
    (x : Lˣ) (squares : ∀ g : G, ∃ y : Lˣ, y^2=g • x/x)
    (eigen : ∀ h : B, ∃ a : Mu, i a=h.val • x/x) :
    ∃ (v k : Lˣ) (θ : G →* Mu), x=v*k^2 ∧ ∀ g, g • v=i (θ g)*v := by
  obtain ⟨b,ω,root,defect,two,onB⟩ := square_class_factor_set B i inj sign fixed x squares eigen
  obtain ⟨t,ht⟩ := detect ω onB
  let θ : G →* Mu := {
    toFun g := t g^2
    map_one' := by rw [ω.primitive_one ht,one_pow]
    map_mul' g h := by
      have z := congrArg (fun u : Mu ↦ u^2) (ht g h)
      simpa only [mul_pow,two,mul_one] using z.symm }
  let d (g : G) := b g/i (t g)
  have coc : IsMulCocycle₁ d := by
    intro g h
    have scale := congrArg i (ht g h)
    simp only [map_mul] at scale
    have prod : b g*(g • b h)=b (g*h)*i (ω.value g h) := by rw [defect]; simp [rootDefect]
    change b (g*h)/i (t (g*h))=g • (b h/i (t h))*(b g/i (t g))
    rw [smul_div',fixed,mul_comm (_ / _) (b g / _),← mul_div_mul_comm,prod,scale,mul_div_mul_right_eq_div]
  obtain ⟨k,hk⟩ := hilbert90_of_faithful_action d coc
  refine ⟨x/k^2,k,θ,(div_mul_cancel ..).symm,fun g ↦ div_eq_iff_eq_mul.mp ?_⟩
  calc
    _ = (g • x/x)/(g • k/k)^2 := by rw [smul_div',smul_pow',div_pow,div_div_div_comm]
    _ = (b g/(b g/i (t g)))^2 := by rw [← root,hk]; exact (div_pow ..).symm
    _ = _ := by change _=i (t g^2); simp [map_pow]

end OggCES.J0.DyadicCohomology

