import OggCES.DyadicInertPrimeKernel
import OggCES.CubicTwistFieldNorm

/-! # Quadratic Dirichlet characters and restrictions between levels -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier CubicCharacter

/-- A nontrivial quadratic character of a cyclic group is its unique
nontrivial character with values in the two square roots of unity. -/
theorem quadratic_eq_one_or_generator {G K : Type*} [Group G] [IsCyclic G] [Field K]
    (χ ψ : G →* Kˣ) (nontrivial : ψ ≠ 1) (c2 : ∀ g, χ g^2=1) (p2 : ∀ g, ψ g^2=1) :
    χ=1 ∨ χ=ψ := by
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α:=G)
  have det (α β : G →* Kˣ) (same : α g=β g) : α=β := by
    ext x
    obtain ⟨k,rfl⟩ := gen x
    rw [map_zpow,map_zpow,same]
  have tr : ψ g≠1 := fun h ↦ nontrivial (det ψ 1 h)
  have roots (u : Kˣ) (sq : u^2=1) : u=1 ∨ u= -1 := by
    have val : (u:K)^2=1 := congrArg Units.val sq
    exact (sq_eq_one_iff.mp val).imp Units.ext Units.ext
  rcases roots (χ g) (c2 g) with e | e
  · exact Or.inl (det χ 1 e)
  · exact Or.inr (det χ ψ (e.trans ((roots _ (p2 g)).resolve_left tr).symm))

/-- Restriction of a Γ₀(N) matrix to a lower level M leaves its integral
entries unchanged. Its diagonal unit is reduced by the usual units map. -/
def lowerGammaZero {M N : ℕ} (d : M∣N) : Gamma0 N →* Gamma0 M :=
  Subgroup.inclusion (fun _ hg ↦ GoodHecke.lower_iff.mpr
    ((Int.natCast_dvd_natCast.mpr d).trans (GoodHecke.lower_iff.mp hg)))

theorem diagonalUnit_lower {M N : ℕ} (d : M∣N) (g : Gamma0 N) :
    diagonalUnit M (lowerGammaZero d g)=ZMod.unitsMap d (diagonalUnit N g) := by
  apply Units.ext
  change (g.val 1 1 : ZMod M) = ZMod.castHom d (ZMod M) (g.val 1 1 : ZMod N)
  rw [map_intCast]

private theorem forget_value {K : Type*} [Field K] {S T : Subfield K} (d : S ≤ T) (f : Additive Sˣ) :
    ((Units.map (Subfield.inclusion d).toMonoidHom).toAdditive f).toMul.val.val = f.toMul.val.val := rfl

/-- The full-tower embedding commutes with forgetful pullback of rational functions. -/
theorem fieldEmbedding_pullFunctions {M N : ℕ} (d : M∣N) (f : Functions M) :
    fieldEmbedding N (Forgetful.pullFunctions d f).toMul.val=fieldEmbedding M f.toMul.val := by
  apply Subtype.ext
  change ((rationalFixedEmbedding N _).val).val = ((rationalFixedEmbedding M _).val).val
  rw [rationalFixedEmbedding_val,rationalFixedEmbedding_val]
  exact congrArg (fun x : IntegralFourier.K ↦ laurentAt one_pos (JFourier.asLaurent ℂ x)) (forget_value (jField_mono d) f)

end OggCES.J0.DyadicCharacter

