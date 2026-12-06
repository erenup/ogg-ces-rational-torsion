import OggCES.GammaOneScalarExtension
import OggCES.LaurentFieldScalarDescent
import Mathlib.FieldTheory.Galois.Infinite

/-! # Galois descent inside the scalar-extended Γ₁(N) function field -/

noncomputable section
namespace OggCES.J1.Fourier

open OggCES.J0 ModularCurve CongruenceFourier

/-- Coefficientwise conjugation commutes with the width-one embedding of Laurent
series over the algebraic constants. -/
private theorem algebraic_germ_galois (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    (y : LaurentSeries algebraicConstants) :
    coefficientEquiv (complexLift σ).toRingEquiv (algebraicAt one_pos y) =
      algebraicAt one_pos (FourierGalois.act algebraicConstants σ.toRingEquiv y) := by
  change coefficientEquiv _ (laurentAt one_pos _) = laurentAt one_pos _
  rw [laurentAt_galois]
  apply congrArg (laurentAt one_pos)
  ext i
  exact complexLift_agrees σ (y.coeff i)

theorem scalarImage_fixed_iff (N : ℕ) [NeZero N] (x : tower) :
    (x.val ∈ scalarImage N ∧ ∀ σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants,
      towerGalois σ x = x) ↔ ∃ q : x1FunctionField N, (towerEmbedding N q).val = x := by
  constructor
  · rintro ⟨⟨y,hy,yx⟩,fix⟩
    let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
    let _ : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
    have stable (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
        FourierGalois.act algebraicConstants σ.toRingEquiv y = y := by
      apply (algebraicAt one_pos).injective
      rw [← algebraic_germ_galois, yx, ← towerGalois_val, fix]
    have rational (i : ℤ) : ∃ c : ℚ, algebraMap ℚ algebraicConstants c = y.coeff i := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) _).mpr
      intro σ
      exact congrArg (fun v : LaurentSeries algebraicConstants ↦ v.coeff i) (stable σ)
    choose c hc using rational
    let q : LaurentSeries ℚ := {
      coeff := c
      isPWO_support' := y.isPWO_support.mono fun i hi zi ↦
        hi ((map_eq_zero (algebraMap ℚ algebraicConstants)).mp ((hc i).trans zi)) }
    have eqn : coeffEmb algebraicConstants q = y := HahnSeries.ext (funext hc)
    have mem : q ∈ x1FunctionField N := (rational_mem_algebraic_baseChange_iff _ q).mp (eqn.symm ▸ hy)
    refine ⟨⟨q,mem⟩,Subtype.ext ?_⟩
    exact (towerEmbedding_val N _).trans ((algebraicAt_coeffEmb q).symm.trans
      ((congrArg (algebraicAt one_pos) eqn).trans yx))
  · rintro ⟨q,rfl⟩
    refine ⟨⟨coeffEmb algebraicConstants q.val, coeffEmb_mem_laurentBaseChange _ q.property, ?_⟩,
      towerEmbedding_fixed N q⟩
    exact (algebraicAt_coeffEmb q.val).trans (towerEmbedding_val N q).symm

end OggCES.J1.Fourier

