import OggCES.DyadicQuarticDirichlet
import OggCES.DyadicEtaTwistSlash
import OggCES.QuadraticJacobiConductor

/-! # Character realization by one cubed eta quotient and the elliptic factor -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open ModularGroup CongruenceSubgroup CubicCharacter UpperHalfPlane
open scoped MatrixGroups

theorem etaSixCharacter_square (g : SL(2,ℤ)) : (etaSixCharacter g)^2 = signCharacter ℂ g := by
  apply Units.ext
  change (Complex.I^(quarticExponent g).val)^2 = (-1:ℂ)^(quarticExponent g).val
  rw [pow_right_comm,Complex.I_sq]

private theorem etaCubeCharacter_central {t : ℕ} [NeZero t] (odd : Odd t) :
    etaCubeJacobiCharacter t (negativeId t) = 1 := by
  let z : ℍ := ⟨Complex.I,by simp⟩
  have eqn := eta_cube_jacobi_transformation odd (negativeId t) z
  have fixed : (negativeId t).val • z = z := (SL_neg_smul 1 z).trans (one_smul _ _)
  rw [fixed] at eqn
  apply Units.ext
  apply mul_right_cancel₀ (cubeEta_ne_zero (NeZero.pos t) z)
  exact eqn.symm.trans (one_mul _).symm

/-- A finite two-primary congruence character satisfying reflection
compatibility and trivial on -I is sign to exponent zero or one times
the Jacobi multiplier of an explicit divisor t of the level. -/
theorem dyadic_character_eta_divisor {N m k : ℕ} (np : 0 < N) (odd : Odd N) (mp : 0 < m)
    (χ : Gamma0 N →* ℂˣ) (period : CongruenceAt m χ) (kill : ∀ g, (χ g)^(2^k)=1)
    (reflected : χ.comp (reflectGammaZero N) = χ⁻¹) (central : χ (negativeId N)=1) :
    ∃ (t : ℕ+) (lev : (t:ℕ) ∣ N) (b : ℕ), b ≤ 1 ∧
      ∀ g : Gamma0 N, χ g = (signCharacter ℂ g.val)^b *
        (letI : NeZero (t:ℕ) := ⟨t.property.ne'⟩
         etaCubeJacobiCharacter t (gammaAtDivisor lev g)) := by
  obtain ⟨a,φ,_,sq,_,law⟩ := reflected_dyadic_character np odd mp χ period kill reflected central
  obtain ⟨t,lev,eφ⟩ := quadratic_character_jacobi_divisor np odd φ sq
  let : NeZero (t:ℕ) := ⟨t.property.ne'⟩
  have ot := odd.of_dvd_nat lev
  let j := ((t:ℕ)-1)/2
  have ind : (1-((t:ℕ):ℤ))/2 = -(j:ℤ) := by
    obtain ⟨v,hv⟩ := ot
    dsimp [j]
    omega
  let q := a+j
  have fact (g : Gamma0 N) : χ g = (etaSixCharacter g.val)^q *
      etaCubeJacobiCharacter t (gammaAtDivisor lev g) := by
    have proj : ZMod.unitsMap lev (diagonalUnit N g) = diagonalUnit t (gammaAtDivisor lev g) := by
      apply Units.ext
      change ZMod.castHom lev (ZMod t) ((g.val 1 1 : ℤ) : ZMod N) = (g.val 1 1 : ZMod t)
      rw [map_intCast]
    rw [law,eφ,MonoidHom.comp_apply,proj]
    change _ = (etaSixCharacter g.val)^q *
      ((etaSixCharacter g.val)^((1-((t:ℕ):ℤ))/2) * _)
    rw [ind,zpow_neg,zpow_natCast,show q=a+j from rfl,pow_add]
    group
    rfl
  have center := (fact (negativeId N)).symm.trans central
  rw [show (negativeId N).val = -1 from rfl,etaSixCharacter_negative,
    show gammaAtDivisor lev (negativeId N) = negativeId t from rfl,etaCubeCharacter_central ot,mul_one] at center
  have even : Even q := (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ)≠1)).mp
    (show (-1:ℂ)^q=1 from congrArg Units.val center)
  obtain ⟨v,hv⟩ := even
  refine ⟨t,lev,v%2,by omega,fun g ↦ ?_⟩
  have signSq : (signCharacter ℂ g.val)^2=1 := by
    change ((-1:ℂˣ)^(quarticExponent g.val).val)^2=1
    rw [pow_right_comm]; simp
  rw [fact,show q=2*v by omega,pow_mul,etaSixCharacter_square,pow_eq_pow_mod _ signSq]

/-- The function γ₃ᵇ (η(z)/η(tz))³ realizes the prescribed character
on the whole of Γ₀(N). -/
theorem dyadic_character_analytic_realization {N m k : ℕ} (np : 0 < N) (odd : Odd N) (mp : 0 < m)
    (χ : Gamma0 N →* ℂˣ) (period : CongruenceAt m χ) (kill : ∀ g, (χ g)^(2^k)=1)
    (reflected : χ.comp (reflectGammaZero N) = χ⁻¹) (central : χ (negativeId N)=1) :
    ∃ (t : ℕ+) (b : ℕ), (t:ℕ) ∣ N ∧ b ≤ 1 ∧ ∀ (g : Gamma0 N) (z : ℍ),
      gammaThree (g.val • z)^b * cubeEta t (g.val • z) =
        (χ g : ℂ) * (gammaThree z^b * cubeEta t z) := by
  obtain ⟨t,lev,b,hb,law⟩ := dyadic_character_eta_divisor np odd mp χ period kill reflected central
  let : NeZero (t:ℕ) := ⟨t.property.ne'⟩
  refine ⟨t,b,lev,hb,fun g z ↦ ?_⟩
  have act : cubeEta t (g.val • z) = (etaCubeJacobiCharacter t (gammaAtDivisor lev g) : ℂ)*cubeEta t z :=
    eta_cube_jacobi_transformation (odd.of_dvd_nat lev) (gammaAtDivisor lev g) z
  rw [gammaThree_transform,act,law,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow]
  ring

end OggCES.J0.DyadicCharacter

