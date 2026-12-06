module

public import OggCES.WeakOrbitPolynomial
public import OggCES.LaurentEquationDescent

/-! Algebraic equations for each coefficient conjugate of a weak modular
function. The width and the index refer to the original finite-index subgroup. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.WeakOrbit

open Polynomial UpperHalfPlane ModularForm TraceCongruence Function LaurentEvaluation
open scoped MatrixGroups

/-- The Laurent expansion of the full-level invariant j in the width-h parameter. -/
abbrev jAtWidth (K : Type*) [Field K] [CharZero K] (h : ℕ) (hh : 0 < h) : LaurentSeries K :=
  JFourier.asLaurent K (IntegralFourier.substitute h hh.ne' IntegralFourier.j)

theorem change_j {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (ι : K →+* L) (h : ℕ) (hh : 0 < h) :
    LaurentEquation.change ι (jAtWidth K h hh) = jAtWidth L h hh := by
  ext i
  simp only [LaurentEquation.change_coeff,jAtWidth,JFourier.coeff_asLaurent_dilated]
  split_ifs <;> simp

theorem evaluate_j {h : ℕ} (hh : 0 < h) (z : ℍ) :
    Evaluates (jAtWidth ℂ h hh) (Periodic.qParam h z) (analyticJ z) := by
  have nz : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let v : ℍ := ⟨(z:ℂ)/(h:ℂ),by rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]; exact div_pos z.im_pos (by exact_mod_cast hh)⟩
  have ez : dilatePoint h hh v = z := by ext; change (h:ℂ)*((z:ℂ)/h) = z; field_simp
  have eq : Periodic.qParam 1 v = Periodic.qParam h z := by
    simp only [Periodic.qParam,v,Complex.ofReal_one,Complex.ofReal_natCast,div_one]; ring_nf
  simpa only [eq,ez,Evaluates,jAtWidth] using JFourier.hasSum_laurentSeries h hh v

/-- Formal Laurent expansion with the supplied nonnegative Fourier coefficients. -/
abbrev fourier {K : Type*} [Field K] (a : ℕ → K) : LaurentSeries K := ↑(PowerSeries.mk a)

private theorem change_fourier {K L : Type*} [Field K] [Field L] (ι : K →+* L) (a : ℕ → K) :
    LaurentEquation.change ι (fourier a) = fourier (ι ∘ a) := by
  ext i
  simp only [LaurentEquation.change_coeff,fourier,PowerSeries.coeff_coe,PowerSeries.coeff_mk,comp_apply]
  split_ifs <;> simp

theorem evaluates_fourier {a : ℕ → ℂ} {h : ℕ} {f : ℍ → ℂ}
    (hf : Expansion h a f) (z : ℍ) :
    Evaluates (fourier a) (Periodic.qParam h z) (f z) := by
  let inc (n : ℕ) : ℤ := n
  have inj : Injective inc := Int.ofNat_injective
  apply (inj.hasSum_iff _).mp
  · apply (hf z).congr_fun
    intro n
    simp [inc,fourier,PowerSeries.coeff_coe]
  · intro i hi
    have ni : i < 0 := by
      by_contra! pos
      exact hi ⟨i.toNat,Int.toNat_of_nonneg pos⟩
    simp [fourier,PowerSeries.coeff_coe,ni]

/-- One monic equation over the field of Fourier coefficients has degree
equal to the subgroup index and annihilates the Fourier expansion at every
ground-field embedding. No assumed modularity or convergence of the conjugates
is used. -/
theorem equation_all_embeddings {K : Type*} [Field K] [CharZero K] (ι : K →+* ℂ)
    {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ}
    (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w)
    {h : ℕ} (hh : 0 < h) (a : ℕ → K) (coeff : Expansion h (ι ∘ a) f) :
    ∃ Q : K[X][X], Q.Monic ∧ Q.natDegree = Γ.index ∧
      LaurentDescent.eval₂vars (jAtWidth K h hh) (fourier a) Q = 0 ∧
      ∀ (L : Type*) [Field L] [CharZero L] (σ : K →+* L),
        LaurentDescent.eval₂vars (jAtWidth L h hh) (fourier (σ ∘ a)) (Q.map (mapRingHom σ)) = 0 := by
  classical
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  obtain ⟨P,mon,orbit⟩ := analytic_orbit_equation hw hf
  have root (z : ℍ) : (P.map (evalRingHom (analyticJ z))).eval (f z) = 0 := by
    rw [orbit,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2,ℤ)) : SL(2,ℤ) ⧸ Γ))
    simp [branch_mk hf.2.1]
  have vanish : LaurentDescent.eval₂vars (LaurentEquation.change ι (jAtWidth K h hh))
      (LaurentEquation.change ι (fourier a)) P = 0 := by
    rw [change_j,change_fourier]
    apply OrbitReciprocity.eq_of_evaluates hh (f := fun _ ↦ 0) _ (fun z ↦ by simp [Evaluates])
    intro z
    simpa only [root] using LaurentEvaluation.eval₂vars (Periodic.qParam_ne_zero _)
      (evaluate_j hh z) (evaluates_fourier coeff z) P
  obtain ⟨Q,hQ,degree,rel⟩ := LaurentEquation.descend ι _ _ P mon vanish
  refine ⟨Q,hQ,?_,rel,fun L _ _ σ ↦ ?_⟩
  · rw [degree,← mon.natDegree_map (evalRingHom (analyticJ UpperHalfPlane.I)),orbit,
      natDegree_prod_of_monic (h := fun _ _ ↦ monic_X_sub_C _)]
    simp [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  · have eqn := congrArg (LaurentEquation.change σ) rel
    rwa [LaurentEquation.change_eval,change_j,change_fourier,map_zero] at eqn

end OggCES.J0.WeakOrbit
