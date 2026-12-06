import OggCES.DyadicCharacterEtaRealization
import OggCES.DyadicEtaTowerOrders
import OggCES.DyadicTowerEigencharacter
import OggCES.GammaZeroRationalFixed

/-! # Descent of rational-coefficient eigenfunctions through their character -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup CongruenceFourier IntegralFourier FourierDivisor CubicCharacter
  CubicDescent UpperHalfPlane WithZero
open scoped MatrixGroups

/-- Dividing two nonzero rational-coefficient eigenfunctions with the same
character descends their quotient to the rational field of X₀(N). -/
theorem rational_eigenquotient {N : ℕ} (np : 0 < N) {x y : tower} (nx : x ≠ 0) (ny : y ≠ 0)
    (χ : Gamma0 N →* ℂˣ)
    (rx : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ x.val=x.val)
    (ry : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ y.val=y.val)
    (lx : ∀ g : Gamma0 N, (modularSlash g.val x).val = HahnSeries.C (χ g : ℂ)*x.val)
    (ly : ∀ g : Gamma0 N, (modularSlash g.val y).val = HahnSeries.C (χ g : ℂ)*y.val) :
    ∃ f : Functions N, fieldEmbedding N f.toMul.val = x/y := by
  have fixed : x/y ∈ slashFixed (Gamma0 N) := by
    intro g hg
    apply Subtype.ext
    rw [map_div₀]
    change (modularSlash g x).val/(modularSlash g y).val=x.val/y.val
    rw [lx ⟨g,hg⟩,ly ⟨g,hg⟩]
    exact mul_div_mul_left _ _ ((map_ne_zero HahnSeries.C).mpr (χ ⟨g,hg⟩).ne_zero)
  have rat (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
      coefficientEquiv (complexLift σ).toRingEquiv (x/y : tower).val = (x/y : tower).val := by
    change coefficientEquiv _ (x.val / y.val) = x.val / y.val
    rw [map_div₀,rx,ry]
  obtain ⟨f,hf⟩ := (gammaZero_rational_fixed np _).mp ⟨fixed,rat⟩
  have h : fieldEmbedding N f=x/y := hf
  have nf : f≠0 := by
    intro e
    exact div_ne_zero nx ny (h.symm.trans (e ▸ map_zero _))
  exact ⟨Additive.ofMul (Units.mk0 f nf),h⟩

/-- Every nonzero rational-coefficient tower element whose two-power is
fixed by Γ₀(N) factors into a rational function, an explicit cubed eta
quotient and at most one elliptic factor. The formula gives the order of
the rational factor at every point of the upper half-plane. -/
theorem dyadic_rational_eigenfunction {N k : ℕ} (np : 0 < N) (odd : Odd N) (x : tower) (nx : x≠0)
    (rat : ∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ x.val=x.val)
    (fixed : x^(2^k) ∈ slashFixed (Gamma0 N)) :
    ∃ (t : ℕ+) (lev : (t:ℕ) ∣ N) (b : ℕ) (f : Functions N), b ≤ 1 ∧
      x=fieldEmbedding N f.toMul.val * characterRepresentative np odd lev b ∧
      ∀ z : ℍ, -log (towerValuation z (fieldEmbedding N f.toMul.val)) =
        -log (towerValuation z x) - (if analyticJ z=1728 then (b:ℤ) else 0) := by
  have conj : towerConjugation x=x := Subtype.ext (rat complexConjugation)
  obtain ⟨χ,m,per,kill,ref,cent,lx⟩ := character_of_rational_tower_power (by positivity) x nx fixed conj
  obtain ⟨t,lev,b,hb,char⟩ := dyadic_character_eta_divisor np odd m.property χ per kill ref cent
  let : NeZero (t:ℕ) := ⟨t.property.ne'⟩
  let s := characterRepresentative np odd lev b
  have ns : s ≠ 0 := characterRepresentative_nonzero np odd lev b
  have ls (g : Gamma0 N) : (modularSlash g.val s).val = HahnSeries.C (χ g : ℂ)*s.val := by
    rw [char]
    exact characterRepresentative_slash np odd lev b g
  obtain ⟨f,fac⟩ := rational_eigenquotient np nx ns χ rat (characterRepresentative_fixed np odd lev b) lx ls
  refine ⟨t,lev,b,f,hb,?_,fun z ↦ ?_⟩
  · rw [fac]
    exact (div_mul_cancel₀ _ ns).symm
  · rw [fac,map_div₀,log_div ((map_ne_zero _).mpr nx) ((map_ne_zero _).mpr ns),
      ← characterRepresentative_order np odd lev b z]
    dsimp [s]
    abel

end OggCES.J0.DyadicCharacter

