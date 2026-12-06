import OggCES.GammaOneKummer
import OggCES.GammaOnePrimeGenus

/-! # Dividing the open divisor on X₁(N) and unit factorization -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve
variable (N : ℕ) [NeZero N]
local notation "F₀" => x1FunctionField N
local notation "ι" => rationalFunctionHom F₀
local notation "E" => x1FunctionFieldBar N
local notation "C" => AlgebraicClosure ℚ

omit [NeZero N] in
theorem geometricJ_fixed (σ : GaloisGroup) : arithmeticGalois F₀ σ • geometricJ N = geometricJ N := by
  apply Subtype.ext
  exact map_jqModC (σ : C →+* C)

/-- Divide the open part of a rational principal divisor by n and correct its
degree at the rational cusp at infinity. -/
theorem exists_divided_interior_divisor {n : ℕ} {f : F₀} (hf : f ≠ 0)
    (divides : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) → (n : ℤ) ∣ v.ord (ι f)) :
    ∃ D : GeometricDegreeZero N,
      (∀ σ : GaloisGroup, arithmeticGalois F₀ σ • D.val = D.val) ∧
      ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) → (n : ℤ) * D.val v = v.ord (ι f) := by
  classical
  obtain ⟨B,_,fixed,ord⟩ := exists_invariant_principal N hf
  let a (v : GeometricPlace N) := if 0 ≤ v.ord (geometricJ N) then B.val v / (n:ℤ) else 0
  let A : Divisor C E := Finsupp.onFinset B.val.support a (by
    intro v nz
    apply Finsupp.mem_support_iff.mpr
    intro eqn
    exact nz (by simp [a,eqn]))
  have invariant (σ : GaloisGroup) : arithmeticGalois F₀ σ • A = A := by
    let g := arithmeticGalois F₀ σ
    ext v
    rw [SemilinearAut.divisor_smul_apply]
    have j := SemilinearAut.ord_smul g (g⁻¹ • v) (geometricJ N)
    rw [smul_inv_smul,show g • geometricJ N = _ from geometricJ_fixed N σ] at j
    have b : B.val (g⁻¹ • v) = B.val v := by
      rw [← SemilinearAut.divisor_smul_apply,show g • B.val = _ from fixed σ]
    change a (g⁻¹ • v) = a v
    dsimp only [a]
    rw [← j,b]
  let D : GeometricDegreeZero N := ⟨A - Finsupp.single (infinityPlace N) A.degree, by
    rw [Divisor.mem_degZero,map_sub,Divisor.degree_single,geometric_place_degree N,
      Nat.cast_one,mul_one,sub_self]⟩
  refine ⟨D,?_,?_⟩
  · intro σ
    change _ • (A - Finsupp.single (infinityPlace N) A.degree) = _
    rw [smul_sub,invariant σ,SemilinearAut.smul_single,infinity_fixed]
  · intro v hv
    have ne : infinityPlace N ≠ v := by
      rintro rfl
      exact (not_lt_of_ge hv) (infinity_pole N)
    change (n:ℤ) * (A v - Finsupp.single (infinityPlace N) A.degree v) = _
    rw [Finsupp.single_eq_of_ne ne.symm,sub_zero]
    change (n:ℤ) * (if 0 ≤ v.ord (geometricJ N) then B.val v / (n:ℤ) else 0) = _
    rw [if_pos hv,ord v,mul_comm,Int.ediv_mul_cancel (divides v hv)]

/-- The affine unit factorization is equivalent to saturation of the rational
cuspidal subgroup in the actual Jacobian, at every positive exponent. -/
theorem affine_factorization_iff_saturated {n : ℕ} (hn : 0 < n) :
    AffineUnitFactorization N n ↔ SaturatedAt (rationalCuspidalClasses N) n := by
  refine ⟨cuspidal_saturated_of_affine_factorization N hn,fun sat f hf divides ↦ ?_⟩
  obtain ⟨D,fixed,ord⟩ := exists_divided_interior_divisor N hf divides
  let x : rationalJOne N := ⟨Pic0.mk D,fun σ ↦ by
    change arithmeticGalois F₀ σ • Pic0.mk D = Pic0.mk D
    rw [SemilinearAut.pic0_smul_mk]
    exact congrArg Pic0.mk (Subtype.ext (fixed σ))⟩
  have rep : Pic0.mk (n • D) = (n • x).val := by
    change (QuotientAddGroup.mk' _) (n • D) = n • (QuotientAddGroup.mk' _) D
    exact map_nsmul _ _ _
  have cusp : n • x ∈ rationalCuspidalClasses N := by
    apply (mem_rationalCuspidalClasses_iff N (n • x) (n • D)
      (fun σ ↦ by change _ • (n • D.val) = n • D.val; rw [smul_comm,fixed σ]) rep).mpr
    exact ⟨f,hf,fun v hv ↦ by
      change (n • D.val) v = _
      simpa only [Finsupp.smul_apply,nsmul_eq_mul] using ord v hv⟩
  obtain ⟨h,hh,oh⟩ := (mem_rationalCuspidalClasses_iff N x D fixed rfl).mp (sat x cusp)
  refine ⟨f/h^n,h,div_ne_zero hf (pow_ne_zero _ hh),hh,(div_mul_cancel₀ _ (pow_ne_zero _ hh)).symm,?_⟩
  intro v hv
  have hp : v.ord ((ι h)^n) = (n:ℤ)*v.ord (ι h) := by
    simpa only [zpow_natCast] using v.ord_zpow (ι h) (n:ℤ)
  rw [map_div₀,map_pow,div_eq_mul_inv,v.ord_mul ((map_ne_zero _).mpr hf)
    (inv_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hh))),v.ord_inv,hp,← oh v hv,ord v hv,add_neg_cancel]

/-- Part (a) of the Kummer lemma on the actual modular function field. -/
theorem affine_factorization_pow {n : ℕ} (hn : 0 < n) (factor : AffineUnitFactorization N n) (k : ℕ) :
    AffineUnitFactorization N (n^k) :=
  (affine_factorization_iff_saturated N (pow_pos hn k)).mpr
    (((affine_factorization_iff_saturated N hn).mp factor).pow k)

/-- For levels 5 and 7, the Γ₁ factorization holds at every positive
exponent, including those excluded from the general theorem's hypotheses. -/
theorem affine_factorization_five_seven {p : ℕ} [NeZero p] (hp : p = 5 ∨ p = 7)
    {n : ℕ} (hn : 0 < n) : AffineUnitFactorization p n := by
  let _ := jOne_subsingleton_five_seven hp
  apply (affine_factorization_iff_saturated p hn).mpr
  intro x _
  rw [Subsingleton.elim x 0]
  exact (rationalCuspidalClasses p).zero_mem

end OggCES.J1.Cuspidal

