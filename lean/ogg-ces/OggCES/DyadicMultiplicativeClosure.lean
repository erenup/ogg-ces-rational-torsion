import Theorems.Thm_HopfAlgebra_exists_basis_tateOort_two
import Theorems.Thm_Bialgebra_nonempty_bialgEquiv_monoidAlgebra_of_basis_pow_of_comul_eq_tmul_self

/-! # The multiplicative group scheme of order two

Over an integral domain where two is nonzero, a rank-two finite free Hopf
algebra with a second section congruent to its counit modulo two has a
basis `1, t` with `t² = 1` and `Δt = t ⊗ t`. The two sections evaluate the
coordinate `t` at one and minus one.
-/

noncomputable section
namespace OggCES.DyadicClosure

open Coalgebra
open scoped TensorProduct

variable {R H : Type*} [CommRing R] [IsDomain R] [CommRing H] [HopfAlgebra R H]

/-- The multiplicative normal form in the rank-two case of (FG). -/
theorem exists_multiplicative_basis [Module.Finite R H] [Module.Free R H]
    (rank : Module.finrank R H = 2) (h2 : (2 : R) ≠ 0) (q : H →ₐ[R] R)
    (hq : q ≠ Bialgebra.counitAlgHom R H)
    (reduction : ∀ h : H, (2 : R) ∣ q h - counit (R := R) h) :
    ∃ e : Module.Basis (Fin 2) R H, e 0 = 1 ∧
      IsGroupLikeElem R (e 1) ∧ e 1 ^ 2 = 1 ∧ q (e 1) = -1 := by
  obtain ⟨e, a, b, he, hab, hxε, hxx, hΔ, _⟩ := HopfAlgebra.exists_basis_tateOort_two rank
  let x := e 1
  have hqx : q x ≠ 0 := by
    intro hz
    apply hq
    ext h
    have hh : h = e.repr h 0 • (1 : H) + e.repr h 1 • x := by
      conv_lhs => rw [← e.sum_repr h]
      rw [Fin.sum_univ_two, he]
    rw [hh]
    change q (_ + _) = counit (R := R) (_ + _)
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_one,
      Bialgebra.counit_one, hz, show counit (R := R) x = 0 from hxε]
  have hqxa : q x = a := by
    have eqa := congrArg q hxx
    change q (x * x) = q (a • x) at eqa
    rw [map_mul, map_smul, smul_eq_mul] at eqa
    exact mul_right_cancel₀ hqx eqa
  obtain ⟨d, hd⟩ : (2 : R) ∣ a := by
    simpa only [hqxa, show counit (R := R) x = 0 from hxε, sub_zero] using reduction x
  have hdb : d * b = 1 := by
    apply mul_left_cancel₀ h2
    calc
      2 * (d * b) = a * b := by rw [hd, mul_assoc]
      _ = 2 * 1 := by rw [hab, mul_one]
  let t : H := 1 - b • x
  have htε : counit (R := R) t = 1 := by
    simp only [t, map_sub, Bialgebra.counit_one, map_smul, x, hxε, smul_zero, sub_zero]
  have htq : q t = -1 := by
    rw [show t = 1 - b • x from rfl, map_sub, map_one, map_smul, hqxa, smul_eq_mul,
      mul_comm b a, hab]
    ring
  have htsq : t ^ 2 = 1 := by
    have hxx' : x * x = algebraMap R H a * x := by simpa only [Algebra.smul_def] using hxx
    have hab' : algebraMap R H a * algebraMap R H b = 2 := by
      rw [← map_mul, hab, map_ofNat]
    change (1 - b • x) ^ 2 = 1
    rw [Algebra.smul_def]
    linear_combination (algebraMap R H b)^2 * hxx' + (algebraMap R H b * x) * hab'
  have htΔ : comul (R := R) t = t ⊗ₜ[R] t := by
    change comul (R := R) (1 - b • x) = (1 - b • x) ⊗ₜ[R] (1 - b • x)
    rw [map_sub, Bialgebra.comul_one, map_smul, show comul (R := R) x = _ from hΔ,
      Algebra.TensorProduct.one_def]
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_sub, smul_add]
    abel
  have li : LinearIndependent R ![(1 : H), t] := by
    rw [LinearIndependent.pair_iff]
    intro u v huv
    have hσ := congrArg q huv
    have hε := congrArg (counit (R := R)) huv
    rw [map_add, map_smul, map_smul, map_one, htq, map_zero, smul_eq_mul, smul_eq_mul,
      mul_one, mul_neg, mul_one] at hσ
    rw [map_add, map_smul, map_smul, Bialgebra.counit_one, htε, map_zero, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at hε
    have hv : v = 0 := (mul_eq_zero.mp (show 2 * v = 0 by linear_combination hε - hσ)).resolve_left h2
    exact ⟨by simpa only [hv, add_zero] using hε, hv⟩
  let S := Submodule.span R (Set.range ![(1 : H), t])
  have h1mem : (1 : H) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have htmem : t ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hxmem : x ∈ S := by
    have h : d • (1 - t) = x := by
      rw [show t = 1 - b • x from rfl, sub_sub_cancel, smul_smul, hdb, one_smul]
    exact h ▸ S.smul_mem d (S.sub_mem h1mem htmem)
  have sp : ⊤ ≤ S := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change e 0 ∈ S
      rw [he]
      exact h1mem
    · exact hxmem
  refine ⟨Module.Basis.mk li sp, ?_, ?_, ?_, ?_⟩
  · simp [Module.Basis.mk_apply]
  · simpa [Module.Basis.mk_apply] using (show IsGroupLikeElem R t from ⟨htε, htΔ⟩)
  · simpa [Module.Basis.mk_apply] using htsq
  · simpa [Module.Basis.mk_apply] using htq

/-- An isomorphism to the coordinate bialgebra of μ₂. -/
theorem multiplicative_type [Module.Finite R H] [Module.Free R H]
    (rank : Module.finrank R H = 2) (h2 : (2 : R) ≠ 0) (q : H →ₐ[R] R)
    (hq : q ≠ Bialgebra.counitAlgHom R H)
    (reduction : ∀ h : H, (2 : R) ∣ q h - counit (R := R) h) :
    Nonempty (H ≃ₐc[R] MonoidAlgebra R (Multiplicative (ZMod 2))) := by
  obtain ⟨e, he, ht, hs, _⟩ := exists_multiplicative_basis rank h2 q hq reduction
  apply Bialgebra.nonempty_bialgEquiv_monoidAlgebra_of_basis_pow_of_comul_eq_tmul_self
    2 (e 1) ht.comul_eq_tmul_self ht.counit_eq_one hs e
  intro i
  fin_cases i
  · exact he.trans (pow_zero _).symm
  · exact (pow_one _).symm

end OggCES.DyadicClosure
