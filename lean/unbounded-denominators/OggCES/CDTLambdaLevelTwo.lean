module
public import OggCES.CDTLambdaModularity
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
/-! Reduction modulo two on the three labels of the lambda function. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CDTLambdaCoordinate
open ModularGroup Matrix UpperHalfPlane Function Filter
open scoped MatrixGroups Topology

abbrev Label := Fin 2 → ZMod 2

def markZero : Label := ![0,1]
def markOne : Label := ![1,0]
def markLambda : Label := ![1,1]

def entry (v : Label) (z : ℍ) : ℂ :=
  if v = markZero then 0 else if v = markOne then 1 else lambda z

private theorem marks_cases (v : Label) (hv : v ≠ 0) :
    v = markZero ∨ v = markOne ∨ v = markLambda :=
  (by decide : ∀ w : Label, w ≠ 0 → w = markZero ∨ w = markOne ∨ w = markLambda) v hv

@[simp] theorem entry_zero (z : ℍ) : entry markZero z = 0 := by simp [entry]
@[simp] theorem entry_one (z : ℍ) : entry markOne z = 1 := by
  simp [entry,show markOne ≠ markZero by decide]
@[simp] theorem entry_lambda (z : ℍ) : entry markLambda z = lambda z := by
  simp [entry,show markLambda ≠ markZero by decide, show markLambda ≠ markOne by decide]

private def red : SL(2,ℤ) →* SL(2,ZMod 2) := SpecialLinearGroup.map (Int.castRingHom (ZMod 2))

private theorem mark_nonzero (m : SL(2,ZMod 2)) {v : Label} (h : v ≠ 0) : m • v ≠ 0 := by
  intro e
  have := congrArg (fun x : Label ↦ m⁻¹ • x) e
  exact h (by simpa using this)

private def labelGroup : Subgroup SL(2,ℤ) where
  carrier := {g | ∀ z : ℍ, ∃ a b : ℂ, a ≠ 0 ∧
     ∀ v : Label, v ≠ 0 → entry ((red g) • v) (g • z) = a * entry v z + b}
  one_mem' := fun z ↦ ⟨1,0,one_ne_zero,fun _ _ ↦ by simp⟩
  mul_mem' := by
    intro g h hg hh z
    obtain ⟨c,d,nc,eh⟩ := hh z
    obtain ⟨a,b,na,eg⟩ := hg (h • z)
    refine ⟨a*c,a*d+b,mul_ne_zero na nc,fun v nv ↦ ?_⟩
    rw [map_mul, mul_smul, mul_smul, eg _ (mark_nonzero _ nv),eh _ nv]
    ring
  inv_mem' := by
    intro g hg z
    obtain ⟨a,b,na,e⟩ := hg (g⁻¹ • z)
    refine ⟨a⁻¹,-(a⁻¹*b),inv_ne_zero na,fun v nv ↦ ?_⟩
    have eqn := e ((red g)⁻¹ • v) (mark_nonzero _ nv)
    simp only [smul_inv_smul] at eqn
    rw [map_inv]
    field_simp
    linear_combination -eqn

private theorem S_mem_labels : S ∈ labelGroup := by
  intro z
  refine ⟨-1,1,by norm_num,fun v hv ↦ ?_⟩
  rcases marks_cases v hv with rfl|rfl|rfl
  · rw [show red S • markZero = markOne by decide]; simp
  · rw [show red S • markOne = markZero by decide]; simp
  · rw [show red S • markLambda = markLambda by decide]; simp only [entry_lambda,lambda_S]; ring

private theorem T_mem_labels : T ∈ labelGroup := by
  intro z
  have n : 1-lambda z ≠ 0 := sub_ne_zero.mpr (lambda_ne_one z).symm
  refine ⟨1/(1-lambda z), -lambda z/(1-lambda z), one_div_ne_zero n,fun v hv ↦ ?_⟩
  rcases marks_cases v hv with rfl|rfl|rfl
  · rw [show red T • markZero = markLambda by decide]
    simp only [entry_lambda, entry_zero, mul_zero, zero_add, lambda_T]
    rw [show lambda z-1 = -(1-lambda z) by ring,div_neg, neg_div]
  · rw [show red T • markOne = markOne by decide]
    simp
    field_simp
    ring
  · rw [show red T • markLambda = markZero by decide]
    simp
    ring

private theorem all_labels (g : SL(2,ℤ)) : g ∈ labelGroup := by
  have h : Subgroup.closure ({S,T} : Set SL(2,ℤ)) ≤ labelGroup := by
    apply (Subgroup.closure_le labelGroup).mpr
    intro u hu
    rcases hu with rfl|hu
    · exact S_mem_labels
    · exact (Set.mem_singleton_iff.mp hu) ▸ T_mem_labels
  rw [SpecialLinearGroup.SL2Z_generators] at h
  exact h trivial

/-- A common affine change of the three marked values realizes the actual
reduction of any integral modular transformation modulo two. -/
theorem transforms_marks (g : SL(2,ℤ)) (z : ℍ) : ∃ a b : ℂ, a ≠ 0 ∧
    ∀ v : Label, v ≠ 0 →
      entry ((SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) g) • v) (g • z)
        = a * entry v z + b := all_labels g z

/-- The normalized modular lambda is invariant under the full principal subgroup Γ(2). -/
theorem lambda_gamma_two {g : SL(2,ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma 2) (z : ℍ) :
    lambda (g • z) = lambda z := by
  obtain ⟨a,b,_,e⟩ := transforms_marks g z
  rw [CongruenceSubgroup.Gamma_mem'.mp hg] at e
  have eb : b = 0 := by simpa using (e markZero (by decide)).symm
  have ea : a = 1 := by simpa [eb] using (e markOne (by decide)).symm
  simpa [ea,eb] using e markLambda (by decide)


theorem tendsto_lambda : Tendsto lambda atImInfty (𝓝 (0:ℂ)) := by
  have q : Tendsto (fun z : ℍ ↦ Periodic.qParam 2 (z:ℂ)) atImInfty (𝓝 0) :=
    ((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<2)).comp tendsto_coe_atImInfty).mono_right nhdsWithin_le_nhds
  have t := (analytic_coordinate.continuousAt.tendsto.comp q).mul_const 16
  rw [coordinate_zero,zero_mul] at t
  exact t.congr fun z ↦ ((div_eq_iff (by norm_num : (16:ℂ)≠0)).mp (lambda_qParam z)).symm

theorem infinite_range_lambda : (Set.range lambda).Infinite := by
  intro fin
  have haz : (0:ℂ) ∈ Set.range lambda :=
    fin.isClosed.mem_of_tendsto tendsto_lambda (.of_forall Set.mem_range_self)
  obtain ⟨z,eqn⟩ := haz
  exact lambda_ne_zero z eqn

open Polynomial
open scoped Polynomial

private def markedPolynomial (v : Label) : ℂ[X] :=
  if v=markZero then 0 else if v=markOne then 1 else X

private theorem eval_marked (v : Label) (z : ℍ) :
    (markedPolynomial v).eval (lambda z) = entry v z := by
  by_cases h₀ : v=markZero <;> by_cases h₁ : v=markOne <;> simp [markedPolynomial,entry,h₀,h₁,show markOne ≠ markZero by decide]

private def sample (v : Label) : ℤ := if v=markZero then 0 else if v=markOne then 1 else 3

private theorem sample_eval (v : Label) : (markedPolynomial v).eval 3 = (sample v : ℂ) := by
  by_cases h₀ : v=markZero <;> by_cases h₁ : v=markOne <;> simp [markedPolynomial,sample,h₀,h₁,show markOne ≠ markZero by decide]

private theorem distinguishes (m : Matrix (Fin 2) (Fin 2) (ZMod 2)) (d : m.det=1)
    (e : sample (m • markLambda) - sample (m • markZero) =
         3*(sample (m • markOne)-sample (m • markZero))) : m = 1 :=
    (by decide : ∀ w : Matrix (Fin 2) (Fin 2) (ZMod 2), w.det=1 →
      sample (w • markLambda)-sample (w • markZero)=3*(sample (w • markOne)-sample (w • markZero)) → w=1) m d e

/-- The stabilizer inside SL₂(ℤ) is exactly Γ(2). -/
theorem lambda_fixed_iff (g : SL(2,ℤ)) :
    (∀ z : ℍ, lambda (g • z) = lambda z) ↔ g ∈ CongruenceSubgroup.Gamma 2 := by
  refine ⟨fun fix ↦ ?_, fun hg ↦ lambda_gamma_two hg⟩
  let m := red g
  let A := markedPolynomial (m • markLambda) - markedPolynomial (m • markZero)
  let B := X * (markedPolynomial (m • markOne) - markedPolynomial (m • markZero))
  have e : A = B := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_range_lambda.mono
    rintro x ⟨z,rfl⟩
    obtain ⟨a,b,_,act⟩ := transforms_marks g z
    have equiv (v : Label) : entry v (g • z) = entry v z := by
      simp only [entry,fix]
    have n0 := act markZero (by decide)
    have n1 := act markOne (by decide)
    have nL := act markLambda (by decide)
    change entry (m • markZero) (g • z) = _ at n0
    change entry (m • markOne) (g • z) = _ at n1
    change entry (m • markLambda) (g • z) = _ at nL
    simp only [equiv,entry_zero,entry_one,entry_lambda,mul_zero,zero_add,mul_one] at n0 n1 nL
    change A.eval _ = B.eval _
    simp only [A,B,eval_sub,eval_mul,eval_X,eval_marked,n0,n1,nL]
    ring
  have ec := congrArg (Polynomial.eval (3:ℂ)) e
  simp only [A,B,eval_sub,eval_mul,eval_X,sample_eval] at ec
  apply CongruenceSubgroup.Gamma_mem'.mpr
  apply Subtype.ext
  apply distinguishes m.val m.property
  exact_mod_cast ec

end OggCES.J0.CDTLambdaCoordinate
