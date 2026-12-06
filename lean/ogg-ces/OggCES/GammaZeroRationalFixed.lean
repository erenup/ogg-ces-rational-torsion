import OggCES.OrbitCoreFixedField
import OggCES.JFieldIdentification
import Mathlib.FieldTheory.Galois.Infinite

/-! Simultaneous modular and arithmetic invariants at positive level
are precisely the rational Fourier function field used in the induction. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open CongruenceSubgroup

/-- The rational Fourier embedding has width one in the ambient tower. -/
theorem rationalFixedEmbedding_val (N : ℕ) (x : IntegralFourier.jField N) :
    ((rationalFixedEmbedding N x).val).val = laurentAt one_pos (JFourier.asLaurent ℂ x.val) := by
  change embedAt one_pos (IntegralFourier.specialize ℂ x.val) = _
  exact (laurentAt_classical one_pos _).symm

private theorem algebraicAt_galois {w : ℕ} (hw : 0 < w)
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (y : LaurentSeries algebraicConstants) :
    coefficientEquiv (complexLift σ).toRingEquiv (algebraicAt hw y) =
      algebraicAt hw (FourierGalois.act algebraicConstants σ.toRingEquiv y) := by
  change coefficientEquiv _ (laurentAt hw _) = laurentAt hw _
  rw [laurentAt_galois]
  apply congrArg (laurentAt hw)
  ext i
  exact complexLift_agrees σ (y.coeff i)

theorem gammaZero_rational_fixed {N : ℕ} (hn : 0 < N) (x : tower) :
    (x ∈ slashFixed (Gamma0 N) ∧
      ∀ σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants, coefficientEquiv (complexLift σ).toRingEquiv x.val = x.val) ↔
      ∃ z : IntegralFourier.jField N, (rationalFixedEmbedding N z).val = x := by
  constructor
  · rintro ⟨hx,fix⟩
    have mem : x.val ∈ (GlobalTate.field algebraicConstants N hn.ne').toSubfield.map (algebraicAt one_pos) := by
      rw [← gammaZero_arithmetic_field hn]
      exact ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eqn⟩ := mem
    let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
    let _ : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
    have rat (i : ℤ) : ∃ a : ℚ, algebraMap ℚ algebraicConstants a = y.coeff i := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) _).mpr
      intro σ
      have e := fix σ
      rw [← eqn,algebraicAt_galois] at e
      exact congrArg (fun t : LaurentSeries algebraicConstants ↦ t.coeff i) ((algebraicAt one_pos).injective e)
    choose a ha using rat
    let q : LaurentSeries ℚ := { coeff := a, isPWO_support' := y.isPWO_support.mono (by
      intro i hi h0
      apply hi
      exact (map_eq_zero (algebraMap ℚ algebraicConstants)).mp ((ha i).trans h0)) }
    have ratq : FourierBaseChange.coefficients algebraicConstants q = y :=
      HahnSeries.ext (funext fun i ↦ ha i)
    have cq : LaurentDescent.complexify q = LaurentEquation.change algebraicConstants.val.toRingHom y := by
      rw [← ratq]
      apply HahnSeries.ext
      funext i
      exact (map_ratCast algebraicConstants.val.toRingHom (q.coeff i)).symm
    have gen : q ∈ JFourier.generatedField ℚ N hn.ne' := by
      apply (JFourier.generatedField_descent N hn.ne' q).mp
      rw [cq]
      have inc : (GlobalTate.field algebraicConstants N hn.ne').toSubfield ≤
          (GlobalTate.field ℂ N hn.ne').toSubfield.comap (LaurentEquation.change algebraicConstants.val.toRingHom) := by
        apply IntermediateField.adjoin_le_subfield
        · rintro _ ⟨c,rfl⟩
          change LaurentEquation.change _ (algebraMap _ _ c) ∈ GlobalTate.field ℂ N hn.ne'
          rw [LaurentSeries.algebraMap_apply,LaurentEquation.change_C,← LaurentSeries.algebraMap_apply]
          exact IntermediateField.algebraMap_mem _ _
        · rintro _ (rfl | rfl)
          · change LaurentEquation.change algebraicConstants.val.toRingHom (GlobalTate.j algebraicConstants) ∈ GlobalTate.field ℂ N hn.ne'
            have j := WeakOrbit.change_j algebraicConstants.val.toRingHom 1 one_pos
            simp only [WeakOrbit.jAtWidth, IntegralFourier.substitute_one] at j
            rw [j]
            exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
          · change LaurentEquation.change algebraicConstants.val.toRingHom (WeakOrbit.jAtWidth algebraicConstants N hn) ∈ GlobalTate.field ℂ N hn.ne'
            rw [WeakOrbit.change_j]
            exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
      exact inc hy
    rw [← SetLike.mem_coe, ← IntermediateField.coe_toSubfield, ← JFourier.jField_image N hn.ne'] at gen
    obtain ⟨z,hz,ez⟩ := gen
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    rw [rationalFixedEmbedding_val, ← JFourier.complexify_asLaurent, ez, cq]
    exact eqn
  · rintro ⟨z,rfl⟩
    refine ⟨(rationalFixedEmbedding N z).property,fun σ ↦ ?_⟩
    rw [rationalFixedEmbedding_val,laurentAt_galois,← FourierBaseChange.coefficients_asLaurent ℂ,
      FourierGalois.act_rational]

end OggCES.J0.CongruenceFourier
