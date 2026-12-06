module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Descent of rational expressions with rational Laurent expansions -/

@[expose] public section
noncomputable section

namespace OggCES.J0.LaurentDescent

open Polynomial HahnSeries

/-- Extension of coefficients in the Laurent-series field. -/
def complexify : LaurentSeries ℚ →+* LaurentSeries ℂ where
  toFun x := x.map (Rat.castHom ℂ)
  map_one' := HahnSeries.map_one (Rat.castHom ℂ).toMonoidWithZeroHom
  map_zero' := HahnSeries.map_zero (Rat.castHom ℂ).toZeroHom
  map_add' _ _ := HahnSeries.map_add (Rat.castHom ℂ).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (Rat.castHom ℂ).toNonUnitalRingHom

@[simp] theorem coeff_complexify (x : LaurentSeries ℚ) (n : ℤ) :
    (complexify x).coeff n = x.coeff n := rfl

def project (D : ℂ →ₗ[ℚ] ℚ) : LaurentSeries ℂ →+ LaurentSeries ℚ where
  toFun x := x.map D
  map_zero' := HahnSeries.map_zero D.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add D.toAddMonoidHom

@[simp] theorem coeff_project (D : ℂ →ₗ[ℚ] ℚ) (x : LaurentSeries ℂ) (n : ℤ) :
    (project D x).coeff n = D (x.coeff n) := rfl

private theorem project_scalar (D : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : ℚ) :
    D (c * a) = D c * a := by
  calc D (c * a) = D (a • c) := congrArg D ((mul_comm _ _).trans (Rat.cast_smul_eq_qsmul ℂ a c))
       _ = a • D c := D.map_smul a c
       _ = _ := mul_comm _ _

theorem project_smul (D : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (x : LaurentSeries ℚ) :
    project D (c • complexify x) = D c • x := by
  ext i
  simp [HahnSeries.coeff_smul, project_scalar, smul_eq_mul]

/-- This holds even when the Laurent family or the set of exponents is infinite. -/
theorem linearIndependent_complexify {ι : Type*} (v : ι → LaurentSeries ℚ)
    (hv : LinearIndependent ℚ v) : LinearIndependent ℂ (fun i ↦ complexify (v i)) := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro s c h i hi
  by_contra hn
  obtain ⟨D, hD⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  have p := congrArg (project D) h
  simp only [map_sum, project_smul, map_zero] at p
  exact hD (hv s _ p i hi)

theorem project_mul_complexify (D : ℂ →ₗ[ℚ] ℚ) (x : LaurentSeries ℂ) (y : LaurentSeries ℚ) :
    project D (x * complexify y) = project D x * y := by
  classical
  ext n
  have sub : (project D x).support ⊆ x.support :=
    x.support_map_subset D.toAddMonoidHom.toZeroHom
  rw [coeff_project, HahnSeries.coeff_mul, HahnSeries.coeff_mul_left' x.isPWO_support sub]
  rw [map_sum]
  apply Finset.sum_congr
  · ext p
    simp [Finset.mem_antidiagonal, HahnSeries.mem_support]
  · intro p _
    simp [project_scalar]

theorem project_C (D : ℂ →ₗ[ℚ] ℚ) (a : ℂ) :
    project D (HahnSeries.C a) = HahnSeries.C (D a) := by
  ext i
  change D ((HahnSeries.single (0 : ℤ) a).coeff i) = (HahnSeries.single (0 : ℤ) (D a)).coeff i
  by_cases h : i = 0 <;> simp [h]

/-- Evaluation of the nested polynomials used to express functions in j and j(Nz). -/
def eval₂vars {K : Type*} [Field K] (x y : LaurentSeries K) :
    K[X][X] →+* LaurentSeries K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom HahnSeries.C x) y

theorem project_eval (D : ℂ →ₗ[ℚ] ℚ) (x : LaurentSeries ℚ) (A : ℂ[X]) :
    ∃ a : ℚ[X], project D (A.eval₂ HahnSeries.C (complexify x)) = a.eval₂ HahnSeries.C x := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', ep⟩ := hp
    obtain ⟨q', eqn⟩ := hq
    exact ⟨p'+q', by rw [eval₂_add, map_add, ep, eqn, eval₂_add]⟩
  | monomial n c =>
    refine ⟨monomial n (D c), ?_⟩
    rw [eval₂_monomial, eval₂_monomial, ← map_pow, project_mul_complexify, project_C]

private theorem project_eval₂vars (D : ℂ →ₗ[ℚ] ℚ) (x y : LaurentSeries ℚ) (A : ℂ[X][X]) :
    ∃ a : ℚ[X][X], project D (eval₂vars (complexify x) (complexify y) A) = eval₂vars x y a := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', ep⟩ := hp
    obtain ⟨q', eqn⟩ := hq
    exact ⟨p'+q', by rw [map_add, map_add, ep, eqn, map_add]⟩
  | monomial n c =>
    obtain ⟨c', hc⟩ := project_eval D x c
    refine ⟨monomial n c', ?_⟩
    simp only [eval₂vars, coe_eval₂RingHom, eval₂_monomial, ← map_pow, project_mul_complexify, hc]

/-- The rational Laurent series that are rational functions of two rational Laurent
series over ℂ already have a numerator and a nonzero denominator over ℚ. -/
theorem rational_relation {x y f : LaurentSeries ℚ} (A B : ℂ[X][X])
    (nonzero : eval₂vars (complexify x) (complexify y) B ≠ 0)
    (rel : eval₂vars (complexify x) (complexify y) B * complexify f =
      eval₂vars (complexify x) (complexify y) A) :
    ∃ a b : ℚ[X][X], eval₂vars x y b ≠ 0 ∧ f = eval₂vars x y a / eval₂vars x y b := by
  obtain ⟨n, hn⟩ := HahnSeries.support_nonempty_iff.mpr nonzero
  change (eval₂vars (complexify x) (complexify y) B).coeff n ≠ 0 at hn
  obtain ⟨D, hD⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  obtain ⟨a, ha⟩ := project_eval₂vars D x y A
  obtain ⟨b, hb⟩ := project_eval₂vars D x y B
  have nz : eval₂vars x y b ≠ 0 := by
    intro h
    apply hD
    simpa only [coeff_project, HahnSeries.coeff_zero] using
      congrArg (fun u : LaurentSeries ℚ ↦ u.coeff n) (hb.trans h)
  have h := congrArg (project D) rel
  rw [project_mul_complexify, hb, ha, mul_comm] at h
  exact ⟨a, b, nz, (eq_div_iff nz).mpr h⟩

theorem polynomial_range {K : Type*} [Field K] {x y v : LaurentSeries K}
    (h : v ∈ Algebra.adjoin K {x,y}) : ∃ p : K[X][X], eval₂vars x y p = v := by
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact ⟨Polynomial.C X, by simp [eval₂vars]⟩
    · obtain rfl : a = y := ha
      exact ⟨X, by simp [eval₂vars]⟩
  | algebraMap r =>
    exact ⟨Polynomial.C (Polynomial.C r), by simp [eval₂vars, LaurentSeries.algebraMap_apply]⟩
  | add a b _ _ ea eb =>
    obtain ⟨p, rfl⟩ := ea
    obtain ⟨q, rfl⟩ := eb
    exact ⟨p+q, map_add _ _ _⟩
  | mul a b _ _ ea eb =>
    obtain ⟨p, rfl⟩ := ea
    obtain ⟨q, rfl⟩ := eb
    exact ⟨p*q, map_mul _ _ _⟩

theorem eval₂vars_mem {K : Type*} [Field K] (x y : LaurentSeries K) (a : K[X][X]) :
    eval₂vars x y a ∈ IntermediateField.adjoin K {x,y} := by
  let L := IntermediateField.adjoin K ({x,y} : Set (LaurentSeries K))
  have hx : x ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
  have hy : y ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
  have inner (p : K[X]) : p.eval₂ HahnSeries.C x ∈ L := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [eval₂_add]; exact L.add_mem hp hq
    | monomial n c =>
      rw [eval₂_monomial]
      exact L.mul_mem (LaurentSeries.algebraMap_apply K c ▸ L.algebraMap_mem c) (L.pow_mem hx n)
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
  | monomial n c =>
    simp only [eval₂vars, coe_eval₂RingHom, eval₂_monomial]
    exact L.mul_mem (inner c) (L.pow_mem hy n)

/-- Inside the field of complex Laurent series, the intersection of ℂ(x,y)
with rational Laurent series consists of elements of ℚ(x,y). -/
theorem mem_rational_adjoin {x y f : LaurentSeries ℚ}
    (h : complexify f ∈ IntermediateField.adjoin ℂ {complexify x, complexify y}) :
    f ∈ IntermediateField.adjoin ℚ {x,y} := by
  obtain ⟨A, hA, B, hB, rel⟩ := IntermediateField.mem_adjoin_iff_div.mp h
  by_cases zero : B = 0
  · have hf : complexify f = 0 := by simpa [zero] using rel
    rw [(map_eq_zero complexify).mp hf]
    exact zero_mem _
  obtain ⟨a, rfl⟩ := polynomial_range hA
  obtain ⟨b, rfl⟩ := polynomial_range hB
  obtain ⟨a', b', _, e⟩ := rational_relation a b zero ((mul_comm ..).trans ((eq_div_iff zero).mp rel))
  rw [e]
  exact div_mem (eval₂vars_mem x y a') (eval₂vars_mem x y b')

theorem mem_adjoin_iff {x y f : LaurentSeries ℚ} :
    complexify f ∈ IntermediateField.adjoin ℂ {complexify x, complexify y} ↔
      f ∈ IntermediateField.adjoin ℚ {x,y} := by
  refine ⟨mem_rational_adjoin, fun h ↦ ?_⟩
  let L := IntermediateField.adjoin ℂ ({complexify x, complexify y} : Set (LaurentSeries ℂ))
  change complexify f ∈ L
  induction h using IntermediateField.adjoin_induction with
  | mem v hv =>
    rcases hv with rfl | hv
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · obtain rfl : v = y := hv
      exact IntermediateField.subset_adjoin _ _ (by simp)
  | algebraMap c =>
    have coe : complexify (algebraMap ℚ (LaurentSeries ℚ) c) =
        algebraMap ℂ (LaurentSeries ℂ) (c : ℂ) := by
      ext i
      rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply, coeff_complexify]
      change (((HahnSeries.single (0 : ℤ) c).coeff i : ℚ) : ℂ) =
        (HahnSeries.single (0 : ℤ) (c : ℂ)).coeff i
      by_cases hi : i = 0 <;> simp [hi]
    exact coe ▸ L.algebraMap_mem (c : ℂ)
  | add a b _ _ ha hb => exact (map_add complexify a b).symm ▸ L.add_mem ha hb
  | inv a _ ha => exact (map_inv₀ complexify a).symm ▸ L.inv_mem ha
  | mul a b _ _ ha hb => exact (map_mul complexify a b).symm ▸ L.mul_mem ha hb

end OggCES.J0.LaurentDescent
