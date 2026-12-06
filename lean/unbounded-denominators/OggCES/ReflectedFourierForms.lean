module

public import OggCES.TraceCongruence
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! The nontrivial archimedean conjugation of the Fourier coefficients is
realized by reflection of the upper half plane, including at every cusp. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.ReflectedFourier

open UpperHalfPlane ModularForm TraceCongruence Function Filter Complex
open scoped MatrixGroups Manifold Topology ComplexConjugate

/-- Conjugation of integral determinant-one matrices by diag(-1,1). -/
def conjugateMatrix : SL(2,ℤ) →* SL(2,ℤ) where
  toFun g := ⟨!![g 0 0,-g 0 1;-g 1 0,g 1 1],by
    have h := g.property
    rw [Matrix.det_fin_two] at h ⊢
    simpa using h⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g t := by
    apply Subtype.ext
    change !![(g*t) 0 0,-(g*t) 0 1;-(g*t) 1 0,(g*t) 1 1] =
      !![g 0 0,-g 0 1;-g 1 0,g 1 1] * !![t 0 0,-t 0 1;-t 1 0,t 1 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem conjugateMatrix_val (g : SL(2,ℤ)) :
    (conjugateMatrix g).val = !![g 0 0,-g 0 1;-g 1 0,g 1 1] := rfl

private theorem J_mul (g : SL(2,ℤ)) :
    J * (g : GL (Fin 2) ℝ) = (conjugateMatrix g : GL (Fin 2) ℝ) * J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,conjugateMatrix_val]

theorem slash_J (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] J) z = conj (f (J • z)) := by simp [slash_apply]

theorem slash_exchange (k : ℤ) (f : ℍ → ℂ) (g : SL(2,ℤ)) :
    (f ∣[k] J) ∣[k] g = (f ∣[k] conjugateMatrix g) ∣[k] J := by
  rw [SL_slash,SL_slash f,← SlashAction.slash_mul,← SlashAction.slash_mul,J_mul]

theorem qParam_reflect (h : ℕ) (z : ℍ) :
    Periodic.qParam h (J • z : ℍ) = conj (Periodic.qParam h z) := by
  simp only [Periodic.qParam,coe_J_smul,← exp_conj,map_div₀,map_mul,conj_I,conj_ofReal,map_ofNat]
  congr 1
  ring

/-- Analyticity and meromorphy are preserved by conjugating the source and target. -/
theorem conjugate_analytic {H : ℂ → ℂ} {z : ℂ} (hd : AnalyticAt ℂ H z) :
    AnalyticAt ℂ (conj ∘ H ∘ conj) (conj z) := by
  have near := Complex.analyticAt_iff_eventually_differentiableAt.mp hd
  have cts : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
    simpa using (continuous_conj.continuousAt (x := conj z)).tendsto
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [cts.eventually near] with q hq
  exact differentiableAt_conj_conj_iff.mpr hq

theorem conjugate_meromorphic {H : ℂ → ℂ} {z : ℂ} (hm : MeromorphicAt H z) :
    MeromorphicAt (conj ∘ H ∘ conj) (conj z) := by
  obtain ⟨n,hn⟩ := hm
  exact ⟨n,by simpa [Function.comp_def] using conjugate_analytic hn⟩

/-- Reflection is weakly modular for the conjugate subgroup, with the
reflected cusp widths, in every integer weight. -/
theorem weakForm {Γ : Subgroup SL(2,ℤ)} {k : ℤ} {w : SL(2,ℤ) → ℕ}
    {f : ℍ → ℂ} (hf : f ∈ weakForms Γ k w) :
    f ∣[k] J ∈ weakForms (Γ.comap conjugateMatrix) k (w ∘ conjugateMatrix) := by
  obtain ⟨hol,inv,mer⟩ := hf
  refine ⟨hol.slash k J,fun g hg ↦ ?_,fun g ↦ ?_⟩
  · rw [slash_exchange,inv _ hg]
  · rw [slash_exchange]
    obtain ⟨H,m,e⟩ := mer (conjugateMatrix g)
    refine ⟨conj ∘ H ∘ conj,by simpa using conjugate_meromorphic m,fun z ↦ ?_⟩
    rw [slash_J,e,qParam_reflect]
    rfl

/-- The actual reflected function has the coefficientwise conjugate expansion. -/
theorem expansion {k : ℤ} {h : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ} (hf : Expansion h a f) :
    Expansion h (conj ∘ a) (f ∣[k] J) := by
  intro z
  have h0 := (RCLike.hasSum_conj' ℂ).mpr (hf (J • z))
  simpa [slash_J,qParam_reflect] using h0

end OggCES.J0.ReflectedFourier
