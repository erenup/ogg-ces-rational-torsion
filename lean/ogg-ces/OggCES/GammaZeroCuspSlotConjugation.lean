import OggCES.GammaZeroSquarefreeCuspWidths
import Theorems.Thm_ModularCurve_order_coeffMap
import Definitions.Def_ModularCurve_CoeffSemilinearAut

/-! # Cyclotomic conjugation of the two Tate coordinates at a cusp -/

noncomputable section
namespace ModularCurve.Cuspidal
open AlgebraicCurve
open P2MW.S_ModularCurve_card_poles_jqModC_modularFunctionFieldFullC_eq_cuspCount.CuspCountModC

private def conjugateExpansion {K F : Type*} [Field K] [Field F] [Algebra K F]
    (g : SemilinearAut K F) (ι : F →ₐ[K] LaurentSeries K) : F →ₐ[K] LaurentSeries K where
  toRingHom := (coeffMap (SemilinearAut.baseAut g).toRingHom).comp (ι.toRingHom.comp (SemilinearAut.toRingAut g⁻¹).toRingHom)
  commutes' a := by
    change coeffMap (SemilinearAut.baseAut g).toRingHom (ι (g⁻¹ • algebraMap K F a)) = _
    rw [SemilinearAut.smul_algebraMap, ι.commutes, coeffMap_algebraMap]
    exact congrArg _ ((SemilinearAut.baseAut g).apply_symm_apply a)

private theorem map_twisted_expansion {K : Type*} [Field K] (τ : K ≃+* K) (u : Kˣ) (x : LaurentSeries K) :
    coeffMap τ.toRingHom (qTwist u x) =
      qTwist (Units.map τ.toMonoidHom u) (coeffMap τ.toRingHom x) := by
  ext k
  simp only [coeffMap_coeff, qTwist_coeff, map_mul]
  exact congrArg (· * τ (x.coeff k)) (congrArg Units.val ((Units.map τ.toMonoidHom).map_zpow u k))

/-- An automorphism fixing j and j(qᴺ) and sending ζ to ζᵗ sends a cusp
with parameters (a,b) to the cusp with parameters (a,tb). -/
theorem cusp_slot_conjugate (K : Type*) [Field K] (N : ℕ) [NeZero N]
    (g : SemilinearAut K (modularFunctionFieldFullC K N))
    (hj : g • jF K N = jF K N) (hlast : g • jNF K N = jNF K N)
    (ζ : Kˣ) (t : ℕ) (root : Units.map (SemilinearAut.baseAut g).toMonoidHom ζ = ζ^t)
    {a b : ℕ} {w : Place K (modularFunctionFieldFullC K N)} (slot : SlotAt K N ζ a b w) :
    SlotAt K N ζ a (t*b) (g • w) := by
  obtain ⟨ha, ι, γ, pos, h₁, h₂, width⟩ := slot
  refine ⟨ha, conjugateExpansion g ι, γ, pos, ?_, ?_, ?_⟩
  · change coeffMap (SemilinearAut.baseAut g).toRingHom (ι (g⁻¹ • jF K N)) = _
    rw [(inv_smul_eq_iff.mpr hj.symm), h₁, coeffSemilinearAut.coeffMap_qExpand, coeffSemilinearAut.coeffMap_jqModC]
  · change coeffMap (SemilinearAut.baseAut g).toRingHom (ι (g⁻¹ • jNF K N)) = _
    rw [(inv_smul_eq_iff.mpr hlast.symm), h₂, coeffSemilinearAut.coeffMap_qExpand, map_twisted_expansion,
      map_pow, root, ← pow_mul, Nat.mul_assoc, coeffSemilinearAut.coeffMap_jqModC]
  · intro x
    change (g • w).ord x * γ = (coeffMap (SemilinearAut.baseAut g).toRingHom (ι (g⁻¹ • x))).order
    have order := SemilinearAut.ord_smul g w (g⁻¹ • x)
    rw [smul_inv_smul] at order
    rw [order, width, order_coeffMap (SemilinearAut.baseAut g).injective]

end ModularCurve.Cuspidal
