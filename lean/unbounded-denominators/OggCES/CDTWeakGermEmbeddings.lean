module

public import OggCES.CDTKummerIntermediateFields
public import OggCES.CDTWeakLinearDisjoint
public import OggCES.DiscValuation

/-!
# Translated germ embeddings of the bounded-denominator field

Every element of the weak field has a meromorphic realization. Composing
with a modular transformation and taking a germ at a single interior point
gives a field homomorphism. Transformations in the principal congruence
group give the same homomorphism on the rational principal subfield.
-/

@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields

open J0 J0.CongruenceFourier J0.TraceCongruence UpperHalfPlane Filter Function CongruenceSubgroup
open scoped Topology MatrixGroups Manifold

variable {n : ℕ} (hn : 0 < n)

include hn in
theorem weak_realized : (R n).toSubfield ≤ fixedRealizationField ⊥ := by
  have hb : base ≤ fixedRealizationField ⊥ := fun x h ↦
    fixedRealizationField_anti (bot_le : (⊥ : Subgroup SL(2,ℤ)) ≤ Gamma (2*n))
      (principal_le_fixedRealizationField hn ((M n).algebraMap_mem (⟨x,h⟩ : base)))
  let E := Subfield.extendScalars hb
  change R n ≤ E
  rw [R, ite_eq_right hn.ne', IntermediateField.adjoin_le_iff]
  rintro x ⟨Γ, fi, wid, w, wp, f, mod, h, d, b, S, div, sums, rfl⟩
  let a : BoundedForm (2*n) := ⟨Γ, fi, wid, w, wp, f, mod, h, d, b, S, div, sums⟩
  exact a.mem_fixedRealizationField bot_le

def weakRepresentative (x : weakOverPrincipal n) : ℍ → ℂ :=
  (weak_realized hn x.property).choose

theorem weakRepresentative_realizes (x : weakOverPrincipal n) :
    FunctionRealizes (weakRepresentative hn x) x.val :=
  (weak_realized hn x.property).choose_spec.1

def germAtTransform (z : ℍ) (g : SL(2,ℤ)) {f : ℍ → ℂ}
    (mer : ∀ w : ℍ, MeromorphicAt (f ∘ ofComplex) (w : ℂ)) : DiscCenter.germs (z : ℂ) :=
  DiscCenter.germOf _ (fun t ↦ f (g • ofComplex t)) (by
    have h : MeromorphicAt (f ∘ ofComplex) (meromorphicRootMobius g z) := by
      simpa only [meromorphicRootMobius, ofComplex_apply] using mer (g • z)
    apply (h.comp_analyticAt (meromorphicRootMobius_analytic g z)).congr
    filter_upwards with t
    simp [meromorphicRootMobius])

theorem germAtTransform_eq (z : ℍ) (g : SL(2,ℤ)) {f h : ℍ → ℂ} {x : PuiseuxAmbient}
    (hf : FunctionRealizes f x) (hh : FunctionRealizes h x) :
    germAtTransform z g hf.1 = germAtTransform z g hh.1 :=
  Subtype.ext (Germ.coe_eq.mpr (((hf.interiorEqual hh).transform g) z))

include hn in
def translatedGerm (z : ℍ) (g : SL(2,ℤ)) : weakOverPrincipal n →+* DiscCenter.germs (z : ℂ) where
  toFun x := germAtTransform z g (weakRepresentative_realizes hn x).1
  map_zero' := germAtTransform_eq z g (weakRepresentative_realizes hn 0)
    (show FunctionRealizes (fun _ : ℍ ↦ (0 : ℂ)) (0 : PuiseuxAmbient) by
      simpa only [map_zero] using FunctionRealizes.constant 0)
  map_one' := germAtTransform_eq z g (weakRepresentative_realizes hn 1)
    (show FunctionRealizes (fun _ : ℍ ↦ (1 : ℂ)) (1 : PuiseuxAmbient) by
      simpa only [map_one] using FunctionRealizes.constant 1)
  map_add' x y := germAtTransform_eq z g (weakRepresentative_realizes hn (x+y))
    ((weakRepresentative_realizes hn x).binary (weakRepresentative_realizes hn y) (·+·) (·+·) (·+·)
      (fun hf hh ↦ hf.add hh) (fun _ hf hh ↦ hf.add hh) (fun _ _ _ ↦ map_add ..))
  map_mul' x y := germAtTransform_eq z g (weakRepresentative_realizes hn (x*y))
    ((weakRepresentative_realizes hn x).binary (weakRepresentative_realizes hn y) (·*·) (·*·) (·*·)
      (fun hf hh ↦ hf.mul hh) (fun h hf hh ↦ hf.mul h hh) (fun _ _ _ ↦ map_mul ..))

theorem translatedGerm_apply (z : ℍ) (g : SL(2,ℤ)) (x : weakOverPrincipal n)
    {f : ℍ → ℂ} (hf : FunctionRealizes f x.val) :
    ((translatedGerm hn z g x).val : Germ (𝓝[≠] (z : ℂ)) ℂ) = (fun t : ℂ ↦ f (g • ofComplex t)) :=
  congrArg Subtype.val (germAtTransform_eq z g (weakRepresentative_realizes hn x) hf)

@[instance_reducible] def germAlgebra (z : ℍ) : Algebra (M n) (DiscCenter.germs (z : ℂ)) :=
  ((translatedGerm hn z 1).comp (algebraMap (M n) (weakOverPrincipal n))).toAlgebra

/-- Every translate by Γ(2n) fixes the chosen analytic copy of M(n). -/
def translatedEmbedding (z : ℍ) (g : Gamma (2*n)) :
    letI := germAlgebra hn z
    weakOverPrincipal n →ₐ[M n] DiscCenter.germs (z : ℂ) := by
  letI := germAlgebra hn z
  apply AlgHom.mk' (translatedGerm hn z g.val)
  intro c x
  have base (c : M n) : translatedGerm hn z g.val (algebraMap (M n) _ c) =
      translatedGerm hn z 1 (algebraMap (M n) _ c) := by
    obtain ⟨f, hf, hi⟩ := principal_le_fixedRealizationField hn c.property
    apply Subtype.ext
    rw [translatedGerm_apply hn z g.val _ hf, translatedGerm_apply hn z 1 _ hf]
    apply Germ.coe_eq.mpr
    filter_upwards [hi g.val g.property z] with t ht
    simpa only [Function.comp_apply, one_smul] using ht
  rw [Algebra.smul_def, map_mul, base]
  rfl

end OggCES.CDT.WeakFields

