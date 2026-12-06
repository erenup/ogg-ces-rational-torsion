import OggCES.DyadicEtaleChart

/-! # Coordinates on quadratic Artin–Schreier and Kummer algebras -/

noncomputable section
namespace OggCES.DyadicEtaleChart
open Polynomial

/-- In a monic quadratic algebra the elements one and the distinguished root
are an ordered basis. This also covers the split algebra. -/
theorem monic_quadratic_basis {R : Type*} [CommRing R] (f : R[X]) (hm : f.Monic)
    (hd : f.natDegree = 2) :
    ∃ b : Module.Basis (Fin 2) R (AdjoinRoot f), b 0 = 1 ∧ b 1 = AdjoinRoot.root f := by
  let p := AdjoinRoot.powerBasis' hm
  let e : Fin p.dim ≃ Fin 2 := finCongr hd
  refine ⟨p.basis.reindex e, ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, p.basis_eq_pow]
    exact pow_zero _
  · rw [Module.Basis.reindex_apply, p.basis_eq_pow]
    exact pow_one _

theorem chart_basis {R : Type*} [CommRing R] [Nontrivial R] (w : R) :
    ∃ b : Module.Basis (Fin 2) R (AdjoinRoot (equation w)), b 0 = 1 ∧ b 1 = AdjoinRoot.root (equation w) := by
  apply monic_quadratic_basis _ (monic w)
  have h := rank_two w
  rwa [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' (monic w)), Fintype.card_fin] at h

theorem basis_linear_form {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {y : A} (b : Module.Basis (Fin 2) R A) (b0 : b 0 = 1) (b1 : b 1 = y) (x : A) :
    x = algebraMap R A (b.repr x 0) + algebraMap R A (b.repr x 1) * y := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [Fin.sum_univ_two, b0, b1, Algebra.smul_def, mul_one]

theorem basis_pair_independent {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {z : A} (b : Module.Basis (Fin 2) K A) (b0 : b 0 = 1) (b1 : b 1 = z) :
    LinearIndependent K ![(1 : A),z] := by
  have h : ![(1 : A),z] = ⇑b := by
    funext i
    fin_cases i
    · exact b0.symm
    · exact b1.symm
  exact h ▸ b.linearIndependent

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem affine_basis {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {z : A} (b : Module.Basis (Fin 2) K A) (b0 : b 0 = 1) (b1 : b 1 = z)
    (a d : K) (hd : d ≠ 0) :
    let y := algebraMap K A a + algebraMap K A d * z
    ∃ c : Module.Basis (Fin 2) K A, c 0 = 1 ∧ c 1 = y := by
  let y := algebraMap K A a + algebraMap K A d * z
  have eqn : y = a • (1:A) + d • z := by simp only [Algebra.smul_def, mul_one, y]
  have li : LinearIndependent K ![(1 : A),y] := by
    rw [LinearIndependent.pair_iff]
    intro u v h
    have hv : (u + v*a) • (1:A) + (v*d) • z = 0 := by
      simp only [Algebra.smul_def, mul_one, y] at h
      simp only [Algebra.smul_def, mul_one, map_add, map_mul]
      linear_combination h
    have independent : LinearIndependent K ![(1 : A), z] := basis_pair_independent b b0 b1
    have zeros : u + v*a = 0 ∧ v*d = 0 := LinearIndependent.pair_iff.mp independent _ _ hv
    obtain ⟨h₁, h₂⟩ := zeros
    have hv0 := (mul_eq_zero.mp h₂).resolve_right hd
    exact ⟨by simpa only [hv0, zero_mul, add_zero] using h₁, hv0⟩
  let S := Submodule.span K (Set.range ![(1:A), y])
  have hi : (1:A) ∈ S := Submodule.subset_span ⟨0,rfl⟩
  have hy : y ∈ S := Submodule.subset_span ⟨1,rfl⟩
  have hz : z ∈ S := by
    have h := S.smul_mem d⁻¹ (S.sub_mem hy (S.smul_mem a hi))
    simpa only [eqn, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hd, one_smul] using h
  have sp : ⊤ ≤ S := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact b0 ▸ hi
    · exact b1 ▸ hz
  exact ⟨Module.Basis.mk li sp, by simp [Module.Basis.mk_apply], by simp [Module.Basis.mk_apply, y]⟩

/-- A square-class adjustment gives coordinates for the entire quadratic
generic algebra, including its split case, in which the integral equation is
t² + t = w. -/
theorem kummer_chart_coordinates {R K : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (g h : K) (hh : h ≠ 0) (w : R) (hg : g = h^2 * algebraMap R K (1+4*w)) :
    let A := AdjoinRoot (X^2 - C g : K[X])
    ∃ (y : A) (b : Module.Basis (Fin 2) K A), b 0 = 1 ∧ b 1 = y ∧
      y^2 + y = algebraMap K A (algebraMap R K w) ∧
      algebraMap K A h * (1+2*y) = AdjoinRoot.root (X^2 - C g : K[X]) := by
  let f := X^2 - C g
  let A := AdjoinRoot f
  let z : A := AdjoinRoot.root f
  let j := algebraMap K A
  let a := (-1 / 2 : K)
  let d := (2*h)⁻¹
  let y : A := j a + j d*z
  obtain ⟨b, b0, b1⟩ := monic_quadratic_basis f (monic_X_pow_sub_C _ (by decide))
    natDegree_X_pow_sub_C
  obtain ⟨t, t0, t1⟩ := affine_basis b b0 b1 a d (inv_ne_zero (mul_ne_zero two_ne_zero hh))
  have hz : z^2 = j g := by
    have h0 : aeval z f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change aeval z (X^2 - C g) = 0 at h0
    rwa [aeval_sub, aeval_X_pow, aeval_C, sub_eq_zero] at h0
  have c0 : a^2 + a + d^2*g = algebraMap R K w := by
    dsimp only [a,d]
    rw [hg, map_add, map_mul, map_one, map_ofNat]
    field_simp
    ring
  have c1 : 2*a*d+d = 0 := by dsimp only [a]; ring
  have h0 : h*(1+2*a) = 0 := by dsimp only [a]; ring
  have h1 : h*2*d = 1 := by dsimp only [d]; field_simp
  refine ⟨y,t,t0,t1,?_,?_⟩
  · change y^2+y = j _
    calc
      _ = j (a^2+a+d^2*g) + j (2*a*d+d)*z := by
        dsimp only [y]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        linear_combination (j d)^2 * hz
      _ = _ := by rw [c0, c1, map_zero, zero_mul, add_zero]
  · change j h * (1+2*y) = z
    calc
      _ = j (h*(1+2*a)) + j (h*2*d)*z := by
        dsimp only [y]
        simp only [map_mul, map_add, map_one, map_ofNat]
        ring
      _ = _ := by rw [h0, h1, map_one, map_zero, zero_add, one_mul]

end OggCES.DyadicEtaleChart

