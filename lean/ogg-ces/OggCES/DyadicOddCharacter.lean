import OggCES.DyadicTowerMultiplier
import OggCES.DyadicOddParabolics
import OggCES.GammaZeroParabolicCharacters

/-! # The sign and Dirichlet factors of a quadratic tower character at odd level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CongruenceFourier CubicCharacter IntegralFourier
open scoped MatrixGroups

/-- A quadratic character of Γ₀(N) at odd level is sign to the exponent
zero or one times a quadratic Dirichlet character. The Dirichlet character
is even if the modular character kills the central negative identity. -/
theorem quadratic_character_odd_level {K : Type*} [Field K] {N m : ℕ}
    (np : 0 < N) (odd : Odd N) (mp : 0 < m) (χ : Gamma0 N →* Kˣ)
    (period : CongruenceAt m χ) (values : ∀ g, χ g=1 ∨ χ g= -1)
    (central : χ (negativeId N)=1) :
    ∃ (k : ℕ) (ψ : (ZMod N)ˣ →* Kˣ), k ≤ 1 ∧ ψ (-1)=1 ∧ (∀ d, (ψ d)^2=1) ∧
      ∀ g : Gamma0 N, χ g = (signCharacter K g.val)^k * ψ (diagonalUnit N g) := by
  let σ := (signCharacter K).comp (Gamma0 N).subtype
  have sT : σ (translation N) = -1 := by
    change (-1:Kˣ)^(quarticExponent T).val = -1
    rw [quartic_T]; exact pow_one _
  have sC : σ (negativeId N) = 1 := by
    change (-1:Kˣ)^(quarticExponent (-1)).val = 1
    rw [quartic_neg_one]
    change (-1:Kˣ)^2=1
    simp
  have s2 (g : Gamma0 N) : (σ g)^2=1 := by
    change ((-1:Kˣ)^(quarticExponent g.val).val)^2=1
    rw [pow_right_comm]
    simp
  have χ2 (g : Gamma0 N) : (χ g)^2=1 := by rcases values g with e | e <;> rw [e] <;> simp
  obtain ⟨k,le,kt⟩ : ∃ k : ℕ, k≤1 ∧ χ (translation N) = (σ (translation N))^k := by
    rcases values (translation N) with e | e
    · exact ⟨0,by decide,by simpa using e⟩
    · exact ⟨1,by decide,by simpa only [sT,pow_one] using e⟩
  let η := χ / σ^k
  have ev (g : Gamma0 N) : η g = χ g / (σ g)^k := rfl
  have η2 (g : Gamma0 N) : (η g)^2=1 := by rw [ev,div_pow,pow_right_comm (σ g) k 2,χ2,s2,one_pow,div_one]
  have per : CongruenceAt (2*m) η := by
    intro g hg
    have a := period g (TraceCongruence.gamma_anti (dvd_mul_left m 2) hg)
    have b : σ g = 1 := sign_principal_two K (TraceCongruence.gamma_anti (dvd_mul_right 2 m) hg)
    rw [ev,a,b,one_pow,div_one]
  have atT : η (translation N)=1 := by simp only [ev,kt,div_self']
  have pm := Nat.mul_pos (by decide : 0<2) mp
  have atL := (quadratic_parabolic_values odd pm η per η2).symm.trans atT
  obtain ⟨ψ,hψ⟩ := character_of_trivial_parabolics np pm η per atT atL
  have eqn (g : Gamma0 N) : ψ (diagonalUnit N g) = η g := DFunLike.congr_fun hψ g
  refine ⟨k,ψ,le,?_,?_,fun g ↦ ?_⟩
  · have d : diagonalUnit N (negativeId N) = -1 := by apply Units.ext; change ((-1:ℤ):ZMod N) = -1; simp
    rw [← d,eqn,ev,central,sC,one_pow,div_one]
  · intro d
    obtain ⟨g,rfl⟩ := diagonalUnit_surjective np d
    rw [eqn,η2]
  · change χ g = (σ g)^k*ψ (diagonalUnit N g)
    rw [eqn,ev,mul_comm,div_mul_cancel]

/-- In the full arithmetic tower the two factors are obtained from the
rational square itself and the slash action. -/
theorem tower_multiplier_odd_level {N : ℕ} (np : 0 < N) (odd : Odd N) {x : tower}
    (nx : x ≠ 0) (f : jField N) (power : x^2=fieldEmbedding N f) :
    ∃ (k : ℕ) (ψ : (ZMod N)ˣ →* towerˣ), k≤1 ∧ ψ (-1)=1 ∧ (∀ d, (ψ d)^2=1) ∧
      ∀ g : Gamma0 N, modularSlash g.val x =
        (signCharacter tower g.val : tower)^k*(ψ (diagonalUnit N g):tower)*x := by
  obtain ⟨χ,m,period,values,central,law⟩ := quadratic_tower_character nx f power
  obtain ⟨k,ψ,le,eg,sq,eqn⟩ := quadratic_character_odd_level np odd m.property χ period values (central _ rfl)
  exact ⟨k,ψ,le,eg,sq,fun g ↦ by rw [law,eqn,Units.val_mul,Units.val_pow_eq_pow_val]⟩

end OggCES.J0.DyadicCharacter

