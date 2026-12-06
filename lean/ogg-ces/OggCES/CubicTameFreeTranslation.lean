import OggCES.CubicReflectionFaithful
import OggCES.CubicDirichletRank
import OggCES.CubicEtaNineCharacter

/-! # Translation characters in the absence of tame cubic Dirichlet characters -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CubicCharacter CongruenceFourier IntegralFourier PadicDisc FourierDivisor LargePrime CongruenceSubgroup

private theorem dirichlet_powers {N v K : ℕ} (shape : N = 3^v*K) (kp : 0 < K) (cop : Nat.Coprime 3 K)
    (tame : K.totient.Coprime 3) (χ ψ : (ZMod N)ˣ →* MuThree) (nz : ψ ≠ 1) :
    ∃ i : ZMod 3, χ = ψ^i.val := by
  subst N
  exact cubic_dirichlet_line kp cop tame χ ψ nz

/-- At a level 3M with prime-to-three part having totient prime to three,
every supported rational function in A(3M) has translation class a power of
the class of t₉. No away-from-three depletion is required. -/
theorem supported_character_span {M v K : ℕ} (mp : 0 < M) (three : 3 ∣ M) (shape : 3*M = 3^v*K)
    (kp : 0 < K) (cop : Nat.Coprime 3 K) (tame : K.totient.Coprime 3) (f : Functions (3*M))
    (inside : InteriorMultiple 3 f) (support : ∀ n > 0, ¬ 3 ∣ n → rationalFourierPattern 3 (3*M) f n = 0) :
    ∃ i : ZMod 3, IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0 < 3) f).val
      (upperDifference three^i.val) := by
  let tp : 0 < 3 := by decide
  let np := Nat.mul_pos tp mp
  have nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let t := rationalEtaNine np nine
  obtain ⟨χ, ⟨law, ⟨m,period⟩, reflection⟩, _⟩ := translation_character_of_interior mp three f inside support
  obtain ⟨α, hα⟩ := symmetricPart_dirichlet mp m.property χ period
  obtain ⟨_, unit, pattern⟩ := rationalEtaNine_spec np nine
  have allowed : Allowed (openDivisor np.ne') 3 t := ⟨0, by rw [unit, nsmul_zero]⟩
  obtain ⟨ψ, ⟨data, ⟨n,periodψ⟩, reflψ⟩, _⟩ := rational_translation_character mp three t allowed
    (fun k _ _ ↦ congrFun pattern k)
  obtain rfl : upperDifference three = ψ := character_unique (ParabolicNorm.dividedUnit tp t).ne_zero
    (character_etaNine mp three) data
  obtain ⟨β,hβ⟩ := symmetricPart_dirichlet mp n.property (upperDifference three) periodψ
  have nz : β ≠ 1 := by
    intro b
    apply upperDifference_ne_one mp three
    apply symmetricPart_faithful three _ 1 reflψ (fun _ ↦ rfl)
    apply MonoidHom.ext
    intro k
    have e := DFunLike.congr_fun hβ k
    rw [b] at e
    exact e.symm.trans (by change 1 = (1 : MuThree)*1; rw [mul_one])
  obtain ⟨i,eqn⟩ := dirichlet_powers shape kp cop tame α β nz
  have real : χ = upperDifference three^i.val := by
    apply symmetricPart_faithful three _ _ reflection (fun k ↦ congrArg (· ^ i.val) (reflψ k))
    rw [← hα,eqn]
    apply MonoidHom.ext
    intro k
    change (β (diagonalResidue M k))^i.val = ((upperDifference three) k)^i.val*((upperDifference three) (reflect M k))^i.val
    have e := DFunLike.congr_fun hβ k
    change β (diagonalResidue M k) = (upperDifference three) k * (upperDifference three) (reflect M k) at e
    rw [e,mul_pow]
  exact ⟨i, real ▸ law⟩

end OggCES.J0.CubicDescent

