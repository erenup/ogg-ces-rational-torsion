import OggCES.JLineFunctions
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Integral modular forms used to clear poles above algebraic j-values. -/

section
noncomputable section

namespace OggCES.J0.PoleClearing

open UpperHalfPlane ModularForm EisensteinSeries Polynomial
open scoped MatrixGroups Manifold Topology

/-- The two weight-twelve forms in the presentation of j. Both have integral
Fourier coefficients, including the factor 1728 in the numerator. -/
def numerator : ModularForm 𝒮ℒ 12 := (1728 : ℤ) • (E₄.pow 3).mcast (by decide)
def denominator : ModularForm 𝒮ℒ 12 :=
  (E₄.pow 3).mcast (by decide) - (E₆.pow 2).mcast (by decide)

private theorem power_value {k : ℤ} (f : ModularForm 𝒮ℒ k) (n : ℕ) (z : ℍ) :
    (f.pow n) z = f z ^ n := congrFun (ModularForm.coe_pow f n) z

theorem denominator_eq (z : ℍ) : denominator z = 1728 * discriminant z := by
  rw [discriminant_eq_E₄_cube_sub_E₆_sq]
  change (E₄.pow 3) z - (E₆.pow 2) z = _
  rw [power_value, power_value]
  ring

theorem numerator_eq (z : ℍ) : numerator z = analyticJ z * denominator z := by
  rw [analyticJ, denominator_eq]
  change (1728 : ℤ) • (E₄.pow 3) z = _
  rw [power_value, zsmul_eq_mul]
  push_cast
  field_simp [discriminant_ne_zero z]

def homogeneousTerm (d : ℕ) (i : Fin (d+1)) : ModularForm 𝒮ℒ ((d : ℤ)*12) :=
  ((numerator.pow i.val).mul (denominator.pow (d-i.val))).mcast (by
    have hi : (i:ℕ) ≤ d := by omega
    push_cast [Int.ofNat_sub hi]
    ring)

/-- Homogenization using the two integral forms of weight twelve. -/
def clearingForm (P : ℤ[X]) : ModularForm 𝒮ℒ ((P.natDegree : ℤ)*12) :=
  ∑ i : Fin (P.natDegree+1), P.coeff i • homogeneousTerm P.natDegree i

theorem clearingForm_apply (P : ℤ[X]) (z : ℍ) :
    clearingForm P z = denominator z ^ P.natDegree * P.eval₂ (Int.castRingHom ℂ) (analyticJ z) := by
  rw [Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  unfold clearingForm
  let ev : ModularForm 𝒮ℒ ((P.natDegree:ℤ)*12) →+ ℂ :=
    ⟨⟨fun f ↦ f z,rfl⟩,fun _ _ ↦ rfl⟩
  change ev _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change P.coeff i • ((numerator.pow i.val).mul (denominator.pow (P.natDegree-i.val))) z = _
  change P.coeff i • ((numerator.pow i.val) z * (denominator.pow (P.natDegree-i.val)) z) = _
  rw [power_value, power_value, zsmul_eq_mul]
  change _ = denominator z ^ P.natDegree * ((P.coeff i:ℂ) * _)
  have h : i.val + (P.natDegree-i.val) = P.natDegree := by omega
  have e := pow_add (denominator z) i.val (P.natDegree-i.val)
  rw [h] at e
  rw [numerator_eq, mul_pow, e]
  ring

private def qHom (k : ℤ) := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL k

/-- The integral Fourier series before coefficient extension to the complex numbers. -/
def integralClearingForm (P : ℤ[X]) : PowerSeries ℤ :=
  ∑ i : Fin (P.natDegree+1), P.coeff i •
    (((1728 : ℤ) • IntegralFourier.e4^3)^i.val *
      (IntegralFourier.e4^3 - IntegralFourier.e6^2)^(P.natDegree-i.val))

theorem integralClearingForm_qExpansion (P : ℤ[X]) :
    PowerSeries.map (Int.castRingHom ℂ) (integralClearingForm P) = qExpansion 1 (clearingForm P) := by
  let A : PowerSeries ℤ := (1728 : ℤ) • IntegralFourier.e4 ^ 3
  let B : PowerSeries ℤ := IntegralFourier.e4 ^ 3 - IntegralFourier.e6 ^ 2
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have hA : qExpansion 1 numerator = φ A := by
    change qHom 12 ((1728 : ℤ) • _) = _
    simp only [map_zsmul, qHom, ModularForm.qExpansionAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, A, φ, map_pow, IntegralFourier.qExpansion_e4]
  have hB : qExpansion 1 denominator = φ B := by
    change qHom 12 (_ - _) = _
    simp only [map_sub, qHom, ModularForm.qExpansionAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, B, φ, map_pow,
      IntegralFourier.qExpansion_e4, IntegralFourier.qExpansion_e6]
  change φ (∑ i : Fin (P.natDegree+1), P.coeff i • (A^i.val * B^(P.natDegree-i.val))) =
    qHom _ (∑ i : Fin (P.natDegree+1), P.coeff i • homogeneousTerm P.natDegree i)
  simp only [map_sum,map_zsmul,map_mul,map_pow,qHom,ModularForm.qExpansionAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,homogeneousTerm,
    ModularForm.qExpansion_mcast,ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,hA,hB]

theorem clearingForm_integral (P : ℤ[X]) :
    ∃ S : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) S = qExpansion 1 (clearingForm P) :=
  ⟨integralClearingForm P, integralClearingForm_qExpansion P⟩

/-- One nonzero integral polynomial vanishes to a prescribed multiplicity at
each value in a finite set of algebraic j-invariants. -/
theorem polynomial_for_poles {L : Type*} [Field L] [Algebra ℤ L] (s : Finset L) (m : L → ℕ)
    (alg : ∀ z ∈ s, IsAlgebraic ℤ z) :
    ∃ P : ℤ[X], P ≠ 0 ∧ ∀ z ∈ s,
      (X - C z) ^ m z ∣ P.map (Int.castRingHom L) := by
  classical
  choose p nz hp using fun z : s ↦ alg z z.property
  refine ⟨∏ z : s, (p z) ^ m z, Finset.prod_ne_zero_iff.mpr (fun z _ ↦ pow_ne_zero _ (nz z)), ?_⟩
  intro z hz
  let t : s := ⟨z,hz⟩
  have root : (X - C z) ∣ (p t).map (Int.castRingHom L) := by
    apply dvd_iff_isRoot.mpr
    simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def,
      show algebraMap ℤ L = Int.castRingHom L from Subsingleton.elim _ _] using hp t
  rw [Polynomial.map_prod]
  exact (pow_dvd_pow_of_dvd root (m z)).trans (by
    simpa only [Polynomial.map_pow] using
      Finset.dvd_prod_of_mem (fun i : s ↦ ((p i) ^ m i).map (Int.castRingHom L)) (Finset.mem_univ t))

private theorem analytic_on_half {f : ℍ → ℂ} (h : MDiff f) (z : ℍ) :
    AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

/-- Multiplicity at a j-value is a lower bound on the analytic vanishing
order of the clearing form. This includes elliptic points without any
assumption that j is an unramified coordinate. -/
theorem order_clearingForm (P : ℤ[X]) (z : ℍ) (m : ℕ)
    (hd : (X - C (analyticJ z))^m ∣ P.map (Int.castRingHom ℂ)) :
    (m : WithTop ℤ) ≤ meromorphicOrderAt (clearingForm P ∘ ofComplex) (z : ℂ) := by
  obtain ⟨Q, hQ⟩ := hd
  let J := analyticJ ∘ ofComplex
  let D := (denominator : ℍ → ℂ) ∘ ofComplex
  let L (x : ℂ) := J x - analyticJ z
  have hJ := analytic_on_half analyticJ_holomorphic z
  have hD : AnalyticAt ℂ D (z:ℂ) := analytic_on_half denominator.holo' z
  have hL : AnalyticAt ℂ L (z : ℂ) := hJ.sub analyticAt_const
  have hv : L (z : ℂ) = 0 := by simp [L, J]
  have hp : 0 < meromorphicOrderAt L (z : ℂ) :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hL.meromorphicAt).1
      (hv ▸ hL.continuousAt.continuousWithinAt)
  have h₁ : (1 : WithTop ℤ) ≤ meromorphicOrderAt L (z : ℂ) := by
    cases ho : meromorphicOrderAt L (z : ℂ) with
    | top => exact le_top
    | coe a =>
      rw [ho] at hp
      exact_mod_cast (show 1 ≤ a by exact (Int.add_one_le_iff.mpr (by exact_mod_cast hp : 0 < a)))
  have hpow (n : ℕ) : (n : WithTop ℤ) ≤ meromorphicOrderAt (L^n) (z : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,meromorphicOrderAt_mul (hL.pow n).meromorphicAt hL.meromorphicAt, Nat.cast_succ]
      exact add_le_add ih h₁
  have hpoly : AnalyticAt ℂ (Q.eval ∘ J) (z : ℂ) :=
    (Q.differentiable.analyticAt _).comp hJ
  have factor : (clearingForm P ∘ ofComplex) = (D^P.natDegree * (L^m)) * (Q.eval ∘ J) := by
    funext y
    change clearingForm P (ofComplex y) = _ 
    rw [clearingForm_apply, ← Polynomial.eval_map, hQ]
    simp [D,L,J, mul_assoc]
  rw [factor, meromorphicOrderAt_mul ((hD.pow _).mul (hL.pow _)).meromorphicAt hpoly.meromorphicAt,
    meromorphicOrderAt_mul (hD.pow _).meromorphicAt (hL.pow _).meromorphicAt]
  calc
    _ = 0 + (m : WithTop ℤ) + 0 := by simp
    _ ≤ _ := add_le_add (add_le_add (hD.pow _).meromorphicOrderAt_nonneg (hpow m)) hpoly.meromorphicOrderAt_nonneg

/-- Clear every pole of R on the upper half-plane with one integral modular form
and take the analytic extension across the removable singularities. The inputs
specify the finite algebraic j-support and an order bound for each fiber. -/
theorem exists_holomorphic_clearing {R : ℂ → ℂ} (mer : MeromorphicOn R {z | 0 < z.im})
    (s : Finset ℂ) (m : ℂ → ℕ) (alg : ∀ a ∈ s, IsAlgebraic ℤ a)
    (support : ∀ z : ℍ, analyticJ z ∉ s → 0 ≤ meromorphicOrderAt R (z:ℂ))
    (bound : ∀ z : ℍ, analyticJ z ∈ s →
      (0 : WithTop ℤ) ≤ (m (analyticJ z) : WithTop ℤ) + meromorphicOrderAt R (z:ℂ)) :
    ∃ (P : ℤ[X]) (F : ℂ → ℂ), P ≠ 0 ∧ AnalyticOnNhd ℂ F {z | 0 < z.im} ∧
      ∀ z : ℍ, F =ᶠ[𝓝[≠] (z:ℂ)] ((clearingForm P ∘ ofComplex) * R) := by
  obtain ⟨P, nz, van⟩ := polynomial_for_poles s m alg
  let f := (clearingForm P ∘ ofComplex) * R
  have hm : MeromorphicOn f {z | 0 < z.im} := fun x hx ↦ 
    (analytic_on_half (clearingForm P).holo' ⟨x,hx⟩).meromorphicAt.mul (mer x hx)
  refine ⟨P, toMeromorphicNFOn f {z | 0 < z.im}, nz, fun x hx ↦ ?_, fun z ↦
    hm.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos⟩
  let z : ℍ := ⟨x,hx⟩
  apply ((meromorphicNFOn_toMeromorphicNFOn f _ ) hx).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  have hf : AnalyticAt ℂ (clearingForm P ∘ ofComplex) (z:ℂ) := analytic_on_half (clearingForm P).holo' z
  rw [meromorphicOrderAt_toMeromorphicNFOn hm hx]
  change 0 ≤ meromorphicOrderAt ((clearingForm P ∘ ofComplex) * R) (z:ℂ)
  rw [meromorphicOrderAt_mul hf.meromorphicAt (mer x hx)]
  by_cases h : analyticJ z ∈ s
  · exact (bound z h).trans (add_le_add (order_clearingForm P z _ (van _ h)) le_rfl)
  · exact add_nonneg (analytic_on_half (clearingForm P).holo' z).meromorphicOrderAt_nonneg (support z h)

end OggCES.J0.PoleClearing
