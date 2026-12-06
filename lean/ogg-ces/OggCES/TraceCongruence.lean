import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.RingTheory.Trace.Basic

/-! # Descent from integral algebraic Fourier coefficients to integral rational traces

The input `IntegerCDT` is the integer-coefficient unbounded-denominators theorem.
Functions may have poles at cusps other than the cusp with the given Fourier series.
The trace argument uses Galois conjugate forms and the dual of the integral basis.
-/

section
noncomputable section

namespace OggCES.J0.TraceCongruence

open UpperHalfPlane ModularForm Function CongruenceSubgroup NumberField
open scoped MatrixGroups Manifold

private theorem periodic_comp_ofComplex {f : ℍ → ℂ} {h : ℝ} (hf : ∀ τ : ℍ, f (h +ᵥ τ) = f τ) :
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

/-- An honest meromorphic cusp germ pulled back by the period-w parameter.
The values inside the punctured disc encode periodicity of the slash translate. -/
def MeromorphicInParameter (w : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ H : ℂ → ℂ, MeromorphicAt H 0 ∧ ∀ z : ℍ, f z = H (Periodic.qParam w z)

/-- Pulling back a cusp germ along the map between parameters at divisible widths. -/
theorem MeromorphicInParameter.of_dvd {w v : ℕ} (hv : 0 < v) (hwv : w ∣ v)
    {f : ℍ → ℂ} (hf : MeromorphicInParameter w f) : MeromorphicInParameter v f := by
  obtain ⟨d, rfl⟩ := hwv
  have hw : w ≠ 0 := by rintro rfl; simp at hv
  have hd : d ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨H, hH, hq⟩ := hf
  have germ : MeromorphicAt H ((fun x : ℂ ↦ x ^ d) 0) := by simpa [hd] using hH
  refine ⟨H ∘ (fun x : ℂ ↦ x ^ d), germ.comp_analyticAt (g := fun x : ℂ ↦ x ^ d)
    (x := 0) (by fun_prop), fun z ↦ ?_⟩
  rw [hq, Function.comp_apply]
  apply congrArg H
  simp only [Periodic.qParam, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.exp_nat_mul]
  congr 1
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  field_simp

/-- Weakly holomorphic forms with a common finite-index subgroup and cusp parameters. -/
def weakForms (Γ : Subgroup SL(2,ℤ)) (k : ℤ) (w : SL(2,ℤ) → ℕ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ (∀ g ∈ Γ, f ∣[k] g = f) ∧ ∀ g : SL(2,ℤ), MeromorphicInParameter (w g) (f ∣[k] g)}
  zero_mem' := by
    refine ⟨mdifferentiable_const, by simp, fun g ↦ ?_⟩
    exact ⟨0, MeromorphicAt.const 0 0, by simp⟩
  add_mem' := by
    rintro f h ⟨hf,fi,fm⟩ ⟨hh,hi,hm⟩
    refine ⟨hf.add hh, fun g hg ↦ by rw [SlashAction.add_slash,fi g hg,hi g hg], fun g ↦ ?_⟩
    obtain ⟨A,hA,a⟩ := fm g
    obtain ⟨B,hB,b⟩ := hm g
    exact ⟨A+B,hA.add hB, fun z ↦ by simp [SlashAction.add_slash,a z,b z]⟩
  smul_mem' := by
    rintro c f ⟨hol,hi,hm⟩
    have cs (g : SL(2,ℤ)) : (c • f) ∣[k] g = c • (f ∣[k] g) := by
      ext z
      simp [SL_slash_def, mul_assoc]
    refine ⟨mdifferentiable_const.mul hol, fun g hg ↦ by rw [cs,hi g hg], fun g ↦ ?_⟩
    obtain ⟨A,hA,a⟩ := hm g
    exact ⟨c • A, (MeromorphicAt.const c 0).mul hA, fun z ↦ by rw [cs]; exact congrArg (c*·) (a z)⟩

theorem gamma_anti {d m : ℕ} (hm : d ∣ m) : Gamma m ≤ Gamma d := by
  intro g hg
  obtain ⟨a,b,c,e⟩ := Gamma_mem.mp hg
  apply Gamma_mem.mpr
  let j := ZMod.castHom hm (ZMod d)
  exact ⟨by simpa only [map_intCast,map_one,map_zero] using congrArg j a, by simpa only [map_intCast,map_one,map_zero] using congrArg j b,
    by simpa only [map_intCast,map_one,map_zero] using congrArg j c, by simpa only [map_intCast,map_one,map_zero] using congrArg j e⟩

/-- The principal level of a sum can be chosen to be a multiple of the individual levels. -/
def congruence (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gamma m, f ∣[k] g = f}
  zero_mem' := ⟨1,one_pos,by simp⟩
  add_mem' := by
    rintro f h ⟨a,ha,fa⟩ ⟨b,hb,hb'⟩
    exact ⟨a*b,Nat.mul_pos ha hb,fun g hg ↦ by
      rw [SlashAction.add_slash, fa _ (gamma_anti (dvd_mul_right a b) hg),
        hb' _ (gamma_anti (dvd_mul_left b a) hg)]⟩
  smul_mem' := by
    rintro c f ⟨a,ha,hf⟩
    refine ⟨a,ha, fun g hg ↦ ?_⟩
    have h := congrArg (fun (h : ℍ → ℂ) ↦ c • h) (hf g hg)
    convert h using 1
    ext z
    simp [SL_slash_def, mul_assoc]

/-- Convergent expansion on the upper half-plane with parameter exp(2πiz/h). -/
def Expansion (h : ℕ) (a : ℕ → ℂ) (f : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℕ ↦ a n * Periodic.qParam h z ^ n) (f z)

theorem expansion_of_qExpansion {h : ℕ} (hh : 0 < h) {f : ℍ → ℂ}
    (periodic : Periodic (f ∘ ofComplex) (h : ℝ)) (hol : MDiff f) (bdd : IsBoundedAtImInfty f) :
    Expansion h (fun n ↦ (qExpansion (h : ℝ) f).coeff n) f := by
  intro z
  simpa only [smul_eq_mul] using hasSum_qExpansion (by exact_mod_cast hh) periodic hol bdd z

theorem meromorphicInParameter_of_cuspFunction {h : ℕ} (hh : 0 < h) {f : ℍ → ℂ}
    (periodic : Periodic (f ∘ ofComplex) (h : ℝ)) (mer : MeromorphicAt (cuspFunction (h : ℝ) f) 0) :
    MeromorphicInParameter h f :=
  ⟨_,mer,fun z ↦ (eq_cuspFunction z (by exact_mod_cast hh.ne') periodic).symm⟩

/-- A slash translate of a finite-index invariant function always has a positive integral period. -/
theorem exists_periodic_slash {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {k : ℤ} {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[k] g = f) (g : SL(2,ℤ)) :
    ∃ w : ℕ, 0 < w ∧ Periodic ((f ∣[k] g) ∘ ofComplex) (w : ℝ) := by
  obtain ⟨w, hw, _, mem⟩ := Γ.exists_pow_mem_of_index_ne_zero (Subgroup.finiteIndex_iff.mp fi)
    (g * ModularGroup.T * g⁻¹)
  have trans : g * ModularGroup.T ^ (w : ℤ) * g⁻¹ ∈ Γ := by
    simpa only [zpow_natCast, conj_pow] using mem
  have eqn : (f ∣[k] g) ∣[k] (ModularGroup.T ^ (w : ℤ)) = f ∣[k] g := by
    have h := congrArg (fun F : ℍ → ℂ ↦ F ∣[k] g) (inv _ trans)
    simpa only [← SlashAction.slash_mul, mul_assoc, inv_mul_cancel, mul_one] using h
  refine ⟨w, hw, periodic_comp_ofComplex (fun z ↦ ?_)⟩
  have hz := (ModularForm.slash_action_eq'_iff _ _ _ _).mp (congrFun eqn z)
  rw [modular_T_zpow_smul] at hz
  simp only [ModularGroup.coe_T_zpow] at hz
  change (f ∣[k] g) (((w : ℤ) : ℝ) +ᵥ z) =
    (((0 : ℤ) : ℂ) * z + ((1 : ℤ) : ℂ)) ^ k * (f ∣[k] g) z at hz
  simpa using hz

/-- Every holomorphic mathlib modular form on a finite-index subgroup supplies the weak-form
data, including a positive period and an actual analytic cusp germ after each slash translate. -/
theorem exists_weakForms_of_modularForm {Γ : Subgroup SL(2,ℤ)} [fi : Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm Γ k) : ∃ w : SL(2,ℤ) → ℕ, (∀ g, 0 < w g) ∧ (f : ℍ → ℂ) ∈ weakForms Γ k w := by
  have inv (g : SL(2,ℤ)) (hg : g ∈ Γ) : (f : ℍ → ℂ) ∣[k] g = f :=
    f.slash_action_eq' _ ⟨g, hg, rfl⟩
  choose w hw period using exists_periodic_slash fi inv
  refine ⟨w, hw, f.holo', inv, fun g ↦ meromorphicInParameter_of_cuspFunction (hw g) (period g) ?_⟩
  apply AnalyticAt.meromorphicAt
  exact analyticAt_cuspFunction_zero (by exact_mod_cast hw g) (period g)
    (f.holo'.slash k (g : GL (Fin 2) ℝ)) (ModularFormClass.bdd_at_infty_slash f g)

/-- A modular form on a congruence subgroup has a principal congruence level. -/
theorem congruence_of_modularForm {Γ : Subgroup SL(2,ℤ)} (hΓ : IsCongruenceSubgroup Γ)
    {k : ℤ} (f : ModularForm Γ k) : (f : ℍ → ℂ) ∈ congruence k := by
  obtain ⟨m, hm, inc⟩ := hΓ
  exact ⟨m, Nat.pos_of_ne_zero hm, fun g hg ↦ f.slash_action_eq' _ ⟨g, inc hg, rfl⟩⟩

/-- Integer-coefficient CDT in the normalization q=exp(2πiz). A positive integral
width h gives the allowed Puiseux denominator for the convention exp(πiz) as well. -/
def IntegerCDT : Prop :=
  ∀ (Γ : Subgroup SL(2,ℤ)), Γ.FiniteIndex → ∀ (k : ℤ) (w : SL(2,ℤ) → ℕ),
    (∀ g, 0 < w g) → ∀ (f : ℍ → ℂ), f ∈ weakForms Γ k w → ∀ (h : ℕ), 0 < h →
    ∀ a : ℕ → ℤ, Expansion h (fun n ↦ (a n : ℂ)) f → f ∈ congruence k

/-- Two congruence forms of the same weight give a weight-zero congruence quotient
on a common principal subgroup. The equality even holds at zero denominators with
Lean's totalized division. -/
theorem congruence_div {k : ℤ} {f g : ℍ → ℂ} (hf : f ∈ congruence k) (hg : g ∈ congruence k) :
    f / g ∈ congruence 0 := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,gb⟩ := hg
  refine ⟨a*b,Nat.mul_pos ha hb,fun t ht ↦ ?_⟩
  ext z
  have h1 := congrFun (fa t (gamma_anti (dvd_mul_right a b) ht)) z
  have h2 := congrFun (gb t (gamma_anti (dvd_mul_left b a) ht)) z
  rw [SL_slash_apply] at h1 h2 ⊢
  simp only [neg_zero,zpow_zero,mul_one,Pi.div_apply]
  rw [← h1,← h2, mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ z))]

/-- The analytic conditions for a meromorphic modular function at some principal level. -/
def IsCongruenceMeromorphicFunction (f : ℍ → ℂ) : Prop :=
  f ∈ congruence 0 ∧ (∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z : ℂ)) ∧
    ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (f ∣[(0 : ℤ)] g)

/-- The quotient has meromorphic germs on the upper half-plane and at every cusp.
Its numerator and denominator may use different finite-index groups and cusp widths. -/
theorem isCongruenceMeromorphicFunction_div {k : ℤ} {f d : ℍ → ℂ} {Γ Δ : Subgroup SL(2,ℤ)}
    {w v : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g) (hv : ∀ g, 0 < v g)
    (hf : f ∈ weakForms Γ k w) (hd : d ∈ weakForms Δ k v)
    (fc : f ∈ congruence k) (dc : d ∈ congruence k) :
    IsCongruenceMeromorphicFunction (f / d) := by
  obtain ⟨fh, _, fm⟩ := hf
  obtain ⟨dh, _, dm⟩ := hd
  refine ⟨congruence_div fc dc, fun z ↦ ?_, fun g ↦ ?_⟩
  · have analytic {a : ℍ → ℂ} (ha : MDiff a) : AnalyticAt ℂ (a ∘ ofComplex) (z : ℂ) :=
      (UpperHalfPlane.mdifferentiable_iff.mp ha).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    exact (analytic fh).meromorphicAt.div (analytic dh).meromorphicAt
  · let m := w g * v g
    have hm : 0 < m := Nat.mul_pos (hw g) (hv g)
    obtain ⟨A, hA, a⟩ := (fm g).of_dvd hm (dvd_mul_right (w g) (v g))
    obtain ⟨B, hB, b⟩ := (dm g).of_dvd hm (dvd_mul_left (v g) (w g))
    refine ⟨m, hm, A / B, hA.div hB, fun z ↦ ?_⟩
    rw [Pi.div_apply, ← a, ← b, SL_slash_apply, SL_slash_apply, SL_slash_apply]
    simp only [neg_zero, zpow_zero, mul_one, Pi.div_apply]
    rw [mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ z))]

/-- Clearing one common integer denominator before applying integer CDT. -/
theorem rational_of_integerCDT (cdt : IntegerCDT) (Γ : Subgroup SL(2,ℤ)) (fi : Γ.FiniteIndex)
    (k : ℤ) (w : SL(2,ℤ) → ℕ) (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ k w)
    (h : ℕ) (hh : 0 < h) (a : ℕ → ℚ) (he : Expansion h (fun n ↦ (a n : ℂ)) f)
    (m : ℤ) (hm : m ≠ 0) (b : ℕ → ℤ) (clear : ∀ n, (b n : ℚ) = m * a n) : f ∈ congruence k := by
  have hexp : Expansion h (fun n ↦ (b n : ℂ)) ((m : ℂ) • f) := by
    intro z
    have cast (n : ℕ) : (b n : ℂ) = (m : ℂ)*(a n : ℂ) := by exact_mod_cast clear n
    simpa only [cast,Pi.smul_apply,smul_eq_mul,mul_assoc] using (he z).mul_left (m : ℂ)
  have M := cdt Γ fi k w hw _ ((weakForms Γ k w).smul_mem (m : ℂ) hf) h hh b hexp
  simpa [smul_smul,show (m : ℂ) ≠ 0 by exact_mod_cast hm] using (congruence k).smul_mem (m : ℂ)⁻¹ M

private theorem expansion_fincomb {ι : Type*} [Fintype ι] (h : ℕ) (a : ι → ℕ → ℂ)
    (f : ι → ℍ → ℂ) (c : ι → ℂ) (he : ∀ i, Expansion h (a i) (f i)) :
    Expansion h (fun n ↦ ∑ i, c i * a i n) (∑ i, c i • f i) := by
  intro z
  have ht := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ (he i z).mul_left (c i)
  simpa only [Finset.sum_mul, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht

variable {K : Type*} [Field K] [NumberField K]

/-- The integral trace of a product of algebraic integers is an integer inside ℚ. -/
theorem integral_trace (x y : 𝓞 K) : ∃ z : ℤ, (z : ℚ) = Algebra.trace ℚ K ((x:K) * y) :=
  IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (x.property.mul y.property))

/-- The number-field assertion follows from the integer version by forming traces of
all conjugates, then reconstructing the selected conjugate with the trace-dual basis. -/
theorem numberField_of_integerCDT [IsGalois ℚ K] (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ)
    (Γ : Subgroup SL(2,ℤ)) (fi : Γ.FiniteIndex) (k : ℤ) (w : SL(2,ℤ) → ℕ)
    (hw : ∀ g, 0 < w g) (h : ℕ) (hh : 0 < h) (a : ℕ → 𝓞 K)
    (F : Gal(K/ℚ) → ℍ → ℂ) (modular : ∀ s, F s ∈ weakForms Γ k w)
    (coeff : ∀ s, Expansion h (fun n ↦ ι (s (a n))) (F s)) : F 1 ∈ congruence k := by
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
    apply cdt Γ fi k w hw (T i) ((weakForms Γ k w).sum_mem fun s _ ↦ (weakForms Γ k w).smul_mem _ (modular s)) h hh z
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

/-- Each conjugate may use its own finite-index subgroup and cusp widths.
The finite intersection and the products of the widths provide common data for the traces. -/
theorem numberField_of_conjugates [IsGalois ℚ K] (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ)
    (k : ℤ) (h : ℕ) (hh : 0 < h) (a : ℕ → 𝓞 K) (F : Gal(K/ℚ) → ℍ → ℂ)
    (modular : ∀ s, ∃ (Γ : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ),
      Γ.FiniteIndex ∧ (∀ g, 0 < w g) ∧ F s ∈ weakForms Γ k w)
    (coeff : ∀ s, Expansion h (fun n ↦ ι (s (a n))) (F s)) : F 1 ∈ congruence k := by
  classical
  choose Γ w fi pos form using modular
  let v (g : SL(2,ℤ)) := ∏ s, w s g
  have hv (g : SL(2,ℤ)) : 0 < v g := Finset.prod_pos fun s _ ↦ pos s g
  apply numberField_of_integerCDT cdt ι (⨅ s, Γ s) (Subgroup.finiteIndex_iInf fi) k v hv h hh a F _ coeff
  intro s
  obtain ⟨hol, inv, mer⟩ := form s
  exact ⟨hol, fun g hg ↦ inv g (iInf_le Γ s hg), fun g ↦
    (mer g).of_dvd (hv g) (Finset.dvd_prod_of_mem (fun t ↦ w t g) (Finset.mem_univ s))⟩

end OggCES.J0.TraceCongruence
