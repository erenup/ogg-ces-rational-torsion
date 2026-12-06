module
public import OggCES.TraceCongruence

/-! Trace descent for an integer Fourier criterion on a complex vector
space of forms, stable under the rational projections of a Galois orbit. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.TraceCongruence
open UpperHalfPlane ModularForm Function CongruenceSubgroup NumberField
open scoped MatrixGroups Manifold

structure IntegralTraceCriterion (k : ℤ) where
  space : Submodule ℂ (ℍ → ℂ)
  criterion (Γ : Subgroup SL(2,ℤ)) : Γ.FiniteIndex → ∀ (w : SL(2,ℤ) → ℕ),
    (∀ g,0<w g) → ∀ f∈weakForms Γ k w, ∀ (h : ℕ), 0<h → ∀ a : ℕ→ℤ,
      f∈space → Expansion h (fun n ↦ (a n:ℂ)) f → f∈congruence k

def IntegralTraceCriterion.ofIntegerCDT (k : ℤ) (cdt : IntegerCDT) : IntegralTraceCriterion k where
  space := ⊤
  criterion Γ fi w hw f wf h hh a _ ex := cdt Γ fi k w hw f wf h hh a ex

private theorem expansion_fincomb {ι : Type*} [Fintype ι] (h : ℕ) (a : ι → ℕ → ℂ)
    (f : ι → ℍ → ℂ) (c : ι → ℂ) (he : ∀ i, Expansion h (a i) (f i)) :
    Expansion h (fun n ↦ ∑ i, c i * a i n) (∑ i, c i • f i) := by
  intro z
  have ht := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ (he i z).mul_left (c i)
  simpa only [Finset.sum_mul, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht

variable {K : Type*} [Field K] [NumberField K]

private theorem trace_reconstruct [IsGalois ℚ K] {k : ℤ} (crit : IntegralTraceCriterion k) (ι : K →ₐ[ℚ] ℂ)
    (Γ : Subgroup SL(2,ℤ)) (fi : Γ.FiniteIndex) (w : SL(2,ℤ) → ℕ)
    (hw : ∀ g, 0 < w g) (h : ℕ) (hh : 0 < h) (a : ℕ → 𝓞 K)
    (F : Gal(K/ℚ) → ℍ → ℂ) (modular : ∀ s, F s ∈ weakForms Γ k w)
    (ok : ∀ s, F s∈crit.space) (coeff : ∀ s, Expansion h (fun n ↦ ι (s (a n))) (F s)) : F 1 ∈ congruence k := by
  classical
  let b := integralBasis K
  let T (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := ∑ s : Gal(K/ℚ), ι (s (b i)) • F s
  have ht (i n) : (∑ s : Gal(K/ℚ), ι (s (b i)) * ι (s (a n))) =
      (Algebra.trace ℚ K (b i * a n) : ℂ) := by
    calc
      _ = ∑ s : Gal(K/ℚ), ι (s (b i * a n)) := Finset.sum_congr rfl (fun s _ ↦ by simp)
      _ = _ := by rw [← map_sum, ← trace_eq_sum_automorphisms, ι.commutes]; rfl
  have te (i) : Expansion h (fun n ↦ (Algebra.trace ℚ K (b i * a n) : ℂ)) (T i) := by
    simpa only [← ht] using expansion_fincomb h _ F (fun s ↦ ι (s (b i))) coeff
  have tc (i) : T i ∈ congruence k := by
    choose z hz using fun n ↦ integral_trace (RingOfIntegers.basis K i) (a n)
    apply crit.criterion Γ fi w hw (T i) ((weakForms Γ k w).sum_mem fun s _ ↦ (weakForms Γ k w).smul_mem _ (modular s)) h hh z (crit.space.sum_mem fun s _ ↦ crit.space.smul_mem _ (ok s))
    have eqn (n : ℕ) : (z n : ℂ) = (Algebra.trace ℚ K (b i * a n) : ℂ) := by
      have hr : (z n : ℚ) = Algebra.trace ℚ K (b i * a n) := by simpa [b] using hz n
      exact_mod_cast hr
    simpa only [eqn] using te i
  let g := ∑ i, ι (b.traceDual i) • T i
  have hg := expansion_fincomb h _ T (fun i ↦ ι (b.traceDual i)) te
  have reconstruct (n : ℕ) : (∑ i, ι (b.traceDual i) * (Algebra.trace ℚ K (b i * a n) : ℂ)) = ι (a n) := by
    have eqn := congrArg ι (b.traceDual.sum_repr (a n : K))
    simpa [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.smul_def, mul_comm] using eqn
  have eqf : g = F 1 := by
    funext z
    have h1 : HasSum (fun n : ℕ ↦ ι (a n) * Periodic.qParam h z ^ n) (F 1 z) := by simpa using coeff 1 z
    exact (by simpa only [reconstruct] using hg z : HasSum _ _).unique h1
  rw [← eqf]
  exact (congruence k).sum_mem fun i _ ↦ (congruence k).smul_mem _ (tc i)

theorem IntegralTraceCriterion.of_conjugates [IsGalois ℚ K] {k : ℤ} (crit : IntegralTraceCriterion k) (ι : K →ₐ[ℚ] ℂ)
    (h : ℕ) (hh : 0 < h) (a : ℕ → 𝓞 K) (F : Gal(K/ℚ) → ℍ → ℂ)
    (modular : ∀ s, ∃ (Γ : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ),
      Γ.FiniteIndex ∧ (∀ g, 0 < w g) ∧ F s ∈ weakForms Γ k w)
    (ok : ∀s, F s∈crit.space) (coeff : ∀ s, Expansion h (fun n ↦ ι (s (a n))) (F s)) : F 1 ∈ congruence k := by
  classical
  choose Γ w fi pos form using modular
  let v (g : SL(2,ℤ)) := ∏ s, w s g
  have hv (g : SL(2,ℤ)) : 0 < v g := Finset.prod_pos fun s _ ↦ pos s g
  apply trace_reconstruct crit ι (⨅ s, Γ s) (Subgroup.finiteIndex_iInf fi) v hv h hh a F _ ok coeff
  intro s
  obtain ⟨hol, inv, mer⟩ := form s
  exact ⟨hol, fun g hg ↦ inv g (iInf_le Γ s hg), fun g ↦
    (mer g).of_dvd (hv g) (Finset.dvd_prod_of_mem (fun t ↦ w t g) (Finset.mem_univ s))⟩

end OggCES.J0.TraceCongruence
