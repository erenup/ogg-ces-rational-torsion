import OggCES.TernaryAnalyticCharacters
import OggCES.MeromorphicModularity

/-! # Canceling the cubic character of a meromorphic root

At levels one and three the concrete analytic multipliers suffice to
remove the character of every nonzero meromorphic root with invariant
cube. Multiplying the root by the indicated factors also covers their
zeros on the upper half-plane. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open Matrix CongruenceSubgroup UpperHalfPlane Filter
open scoped MatrixGroups Topology

/-- The eta unit of the kernel lemma as an analytic function. -/
def uB (z : ℍ) : ℂ := etaQuotient z ^ 3

def correctedRoot (R : ℂ → ℂ) (i k : ZMod 3) (z : ℍ) : ℂ :=
  R z * (gammaTwo z ^ k.val * etaQuotient z ^ i.val)

private theorem pow_cube (a : ℂ) (n : ℕ) : (a^n)^3 = (a^3)^n := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 3]

/-- The cube identity for the corrected root holds on all punctured
neighbourhoods, including those centered at a zero of j or a pole. -/
theorem correctedRoot_cube_germ {R f : ℂ → ℂ}
    (power : ∀ z : ℍ, R^3 =ᶠ[𝓝[≠] (z : ℂ)] f) (i k : ZMod 3) (z : ℍ) :
    ∀ᶠ w in 𝓝[≠] (z : ℂ), correctedRoot R i k (ofComplex w)^3 =
      f w * (analyticJ (ofComplex w)^k.val * uB (ofComplex w)^i.val) := by
  filter_upwards [power z, mem_nhdsWithin_of_mem_nhds
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw hwpos
  have hp : R (ofComplex w : ℍ)^3 = f w := by
    simpa only [ofComplex_apply_of_im_pos hwpos] using (show R w^3 = f w from hw)
  rw [correctedRoot, mul_pow, mul_pow, hp, pow_cube, pow_cube, gammaTwo_cube, uB]

/-- Level one of analytic cubic descent. The hypothesis on the cube is
a germ identity and allows arbitrary pole values of the radicand. -/
theorem levelOne_cubic_descent {R f : ℂ → ℂ}
    (normal : MeromorphicNFOn R {z | 0 < z.im})
    (power : ∀ z : ℍ, R^3 =ᶠ[𝓝[≠] (z : ℂ)] f)
    (nonzero : ∃ z : ℍ, R z ≠ 0)
    (invariant : ∀ g : SL(2, ℤ), ∀ z : ℍ, f ((g • z : ℍ) : ℂ) = f z) :
    ∃ k : ZMod 3, ∀ g : SL(2, ℤ), ∀ z : ℍ,
      correctedRoot R 0 k (g • z) = correctedRoot R 0 k z := by
  obtain ⟨ψ, law, _, _⟩ := meromorphicRoot_character (Γ := ⊤) (by decide : 0 < 3)
    normal power nonzero (fun g ↦ invariant g.val)
  let lift : SL(2, ℤ) →* (⊤ : Subgroup SL(2, ℤ)) :=
    (MonoidHom.id _).codRestrict ⊤ (fun _ ↦ trivial)
  let χ := ψ.comp lift
  obtain ⟨k, eqn, _⟩ := existsUnique_thetaTwo_power χ⁻¹
  refine ⟨k, fun g z ↦ ?_⟩
  have transform : R ((g • z : ℍ) : ℂ) = ((χ g).val : ℂ) * R z := law (lift g) z
  have cancel : χ g * (thetaTwo g)^k.val = 1 := by
    change χ g * (thetaTwo ^ k.val) g = 1
    rw [eqn]
    exact mul_inv_cancel _
  have scalar : ((χ g).val : ℂ) * ((thetaTwo g).val : ℂ)^k.val = 1 :=
    congrArg (fun u : MuThree ↦ (u.val : ℂ)) cancel
  simp only [correctedRoot, ZMod.val_zero, pow_zero, mul_one, transform, gammaTwo_transform, mul_pow]
  linear_combination (norm := ring) R z * gammaTwo z ^ k.val * scalar

/-- Level three of analytic cubic descent, using the two actual functions
in the kernel lemma. Together with `correctedRoot_cube_germ` this gives
the corrected invariant root and its cube. -/
theorem levelThree_cubic_descent {R f : ℂ → ℂ}
    (normal : MeromorphicNFOn R {z | 0 < z.im})
    (power : ∀ z : ℍ, R^3 =ᶠ[𝓝[≠] (z : ℂ)] f)
    (nonzero : ∃ z : ℍ, R z ≠ 0)
    (invariant : ∀ g : Gamma0 3, ∀ z : ℍ, f ((g.val • z : ℍ) : ℂ) = f z) :
    ∃ ik : ZMod 3 × ZMod 3, ∀ g : Gamma0 3, ∀ z : ℍ,
      correctedRoot R ik.1 ik.2 (g.val • z) = correctedRoot R ik.1 ik.2 z := by
  obtain ⟨χ, law, _, _⟩ := meromorphicRoot_character (by decide : 0 < 3)
    normal power nonzero invariant
  obtain ⟨ik, eqn, _⟩ := existsUnique_analytic_characters χ⁻¹
  refine ⟨ik, fun g z ↦ ?_⟩
  have cancel : χ g * basisCharacter ik.1 ik.2 g = 1 := by
    rw [eqn]
    exact mul_inv_cancel _
  have scalar : ((χ g).val : ℂ) * (((thetaTwo g.val).val : ℂ)^ik.2.val *
      ((thetaB g).val : ℂ)^ik.1.val) = 1 := congrArg (fun u : MuThree ↦ (u.val : ℂ)) cancel
  simp only [correctedRoot, law, gammaTwo_transform, etaQuotient_transform, mul_pow]
  linear_combination (norm := ring)
    R z * (gammaTwo z ^ ik.2.val * etaQuotient z ^ ik.1.val) * scalar

end OggCES.J0.CubicCharacter
