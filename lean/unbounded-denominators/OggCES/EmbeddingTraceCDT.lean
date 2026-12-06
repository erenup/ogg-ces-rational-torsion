module

public import OggCES.CongruenceFourierField

/-! Trace descent along all complex embeddings of an arbitrary number field.
The modular groups and cusp widths of the conjugate forms may vary. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.TraceCongruence

open UpperHalfPlane NumberField Function
open scoped MatrixGroups

variable {K : Type*} [Field K] [NumberField K]

private theorem expansion_linear_combination {I : Type*} [Fintype I] {h : ℕ}
    {b : I → ℕ → ℂ} {F : I → ℍ → ℂ} (c : I → ℂ) (hf : ∀ i, Expansion h (b i) (F i)) :
    Expansion h (fun n ↦ ∑ i, c i * b i n) (∑ i, c i • F i) := by
  intro z
  simpa only [Finset.sum_mul, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ (hf i z).mul_left (c i)

/-- An integral expansion and its analytic conjugates at every complex embedding
have congruence level once integer CDT holds. -/
theorem numberField_of_embeddings (cdt : IntegerCDT) (k : ℤ) {h : ℕ} (hh : 0 < h)
    (a : ℕ → 𝓞 K) (F : (K →ₐ[ℚ] ℂ) → ℍ → ℂ)
    (forms : ∀ s, ∃ (Γ : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ),
      Γ.FiniteIndex ∧ (∀ g, 0 < w g) ∧ F s ∈ weakForms Γ k w)
    (coeff : ∀ s, Expansion h (fun n ↦ s (a n)) (F s)) (ι : K →ₐ[ℚ] ℂ) :
    F ι ∈ congruence k := by
  classical
  choose Γ w fi pos form using forms
  let v (g : SL(2,ℤ)) := ∏ s, w s g
  have hv (g : SL(2,ℤ)) : 0 < v g := Finset.prod_pos fun s _ ↦ pos s g
  have common (s) : F s ∈ weakForms (⨅ t, Γ t) k v := by
    obtain ⟨hol, inv, mer⟩ := form s
    exact ⟨hol, fun g hg ↦ inv g (iInf_le Γ s hg), fun g ↦
      (mer g).of_dvd (hv g) (Finset.dvd_prod_of_mem (fun t ↦ w t g) (Finset.mem_univ s))⟩
  let b := integralBasis K
  let T (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := ∑ s : K →ₐ[ℚ] ℂ, s (b i) • F s
  have traceCoeff (i n) : (∑ s : K →ₐ[ℚ] ℂ, s (b i) * s (a n)) =
      (Algebra.trace ℚ K (b i * a n) : ℂ) := by
    simpa only [map_mul,eq_ratCast] using (trace_eq_sum_embeddings ℂ (K := ℚ) (x := b i * a n)).symm
  have expand (i) : Expansion h (fun n ↦ (Algebra.trace ℚ K (b i * a n) : ℂ)) (T i) := by
    simpa only [← traceCoeff] using expansion_linear_combination (fun s ↦ s (b i)) coeff
  have traceForm (i) : T i ∈ congruence k := by
    choose c hc using fun n ↦ integral_trace (RingOfIntegers.basis K i) (a n)
    apply cdt _ (Subgroup.finiteIndex_iInf fi) k v hv _ ((weakForms _ k v).sum_mem
      fun s _ ↦ (weakForms _ k v).smul_mem _ (common s)) h hh c
    have cast (n) : (c n : ℂ) = (Algebra.trace ℚ K (b i * a n) : ℂ) := by
      have e : (c n : ℚ) = Algebra.trace ℚ K (b i * a n) := by simpa [b] using hc n
      exact_mod_cast e
    simpa only [cast] using expand i
  have recover (n) : (∑ i, ι (b.traceDual i) * (Algebra.trace ℚ K (b i * a n) : ℂ)) = ι (a n) := by
    simpa [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.smul_def, mul_comm]
      using congrArg ι (b.traceDual.sum_repr (a n : K))
  have equality : (∑ i, ι (b.traceDual i) • T i) = F ι := by
    funext z
    have e := expansion_linear_combination (fun i ↦ ι (b.traceDual i)) expand z
    exact ((by simpa only [recover] using e) : HasSum _ _).unique (coeff ι z)
  rw [← equality]
  exact (congruence k).sum_mem fun i _ ↦ (congruence k).smul_mem _ (traceForm i)

/-- Constructing analytic conjugates for the given input expansion suffices
for number-field CDT, even when the coefficient field is not normal. -/
theorem numberFieldCDT_of_embeddings (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ)
    (realize : ∀ (Γ : Subgroup SL(2,ℤ)), Γ.FiniteIndex → ∀ (k : ℤ) (w : SL(2,ℤ) → ℕ),
      (∀ g, 0 < w g) → ∀ (f : ℍ → ℂ), f ∈ weakForms Γ k w →
      ∀ (h : ℕ), 0 < h → ∀ (a : ℕ → 𝓞 K), Expansion h (fun n ↦ ι (a n)) f →
      ∀ s : K →ₐ[ℚ] ℂ, ∃ (F : ℍ → ℂ) (Δ : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ),
        Δ.FiniteIndex ∧ (∀ g, 0 < v g) ∧ F ∈ weakForms Δ k v ∧ Expansion h (fun n ↦ s (a n)) F) :
    CongruenceFourier.NumberFieldCDT ι := by
  intro Γ fi k w hw f hf h hh a he
  choose F Δ v fi' pos form coeff using realize Γ fi k w hw f hf h hh a he
  have eq : F ι = f := funext fun z ↦ (coeff ι z).unique (he z)
  rw [← eq]
  exact numberField_of_embeddings cdt k hh a F (fun s ↦ ⟨Δ s,v s,fi' s,pos s,form s⟩) coeff ι

end OggCES.J0.TraceCongruence
