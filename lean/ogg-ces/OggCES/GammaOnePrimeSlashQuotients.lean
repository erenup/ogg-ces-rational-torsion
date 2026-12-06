import OggCES.GammaOneShiftedPrimeCharacter
import OggCES.GammaOneCongruenceRadicals
import OggCES.GammaOneArithmeticDilation
import OggCES.GammaOneHeckeResidues

/-! # Congruence radicals for every modular translate in prime-level descent -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open ModularCurve ModularGroup CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Dilation OggCES.J1.Cuspidal
open scoped MatrixGroups

private def powerRatios {G L : Type*} [Group G] [Field L] (ρ : G →* (L ≃+* L))
    (n : ℕ) (x : L) (nx : x≠0) : Subgroup G where
  carrier := {g | ∃ y : L, y^n=ρ g x / x}
  one_mem' := ⟨1,by rw [one_pow,map_one]; exact (div_self nx).symm⟩
  mul_mem' := by
    rintro g h ⟨y,hy⟩ ⟨z,hz⟩
    refine ⟨ρ g z * y,?_⟩
    rw [mul_pow,← map_pow,hz,map_div₀,hy,map_mul]
    change ρ g (ρ h x) / ρ g x * (ρ g x / x) = _
    exact div_mul_div_cancel₀ ((map_ne_zero _).mpr nx)
  inv_mem' := by
    rintro g ⟨y,hy⟩
    refine ⟨(ρ g⁻¹ y)⁻¹,?_⟩
    rw [inv_pow,← map_pow,hy,map_div₀,inv_div]
    have eqn : ρ g⁻¹ (ρ g x) = x := by
      change (ρ g⁻¹ * ρ g) x=x
      rw [← map_mul,inv_mul_cancel,map_one]; rfl
    rw [eqn]

/-- A radical of the translation quotient yields radicals of every slash quotient after dilation. -/
theorem slash_quotients_of_translated_root {p ℓ : ℕ} [NeZero p] (f : (x1FunctionField p)ˣ)
    (translated : ∃ v : tower, v^ℓ = rationalShift (NeZero.pos p) (Fourier.towerEmbedding p f.val).val /
      (Fourier.towerEmbedding p f.val).val) :
    let x := towerDivide (NeZero.pos p) (Fourier.towerEmbedding p f.val).val
    ∀ g : SL(2,ℤ), ∃ y : tower, y^ℓ=modularSlash g x / x := by
  let hp := NeZero.pos p
  let a := (Fourier.towerEmbedding p f.val).val
  let x := towerDivide hp a
  have nz : a≠0 := (map_ne_zero ((slashFixed (Gamma1 p)).subtype.comp (Fourier.towerEmbedding p))).mpr f.ne_zero
  have nx : x≠0 := (map_ne_zero _).mpr nz
  obtain ⟨v,hv⟩ := translated
  obtain ⟨y,hy⟩ := translated_root_to_parabolic hp hv
  let H := powerRatios modularGroupAction ℓ x nx
  have upper : a ∈ slashFixed (Gamma1 (p*1)) := by
    rw [Nat.mul_one]; exact (Fourier.towerEmbedding p f.val).property
  have fixed := divided_shifted_invariant hp upper
  have all : H=⊤ := by
    apply top_unique
    rw [← shifted_and_translation_generate hp,Subgroup.closure_le]
    rintro g (rfl|hg)
    · exact ⟨y,hy⟩
    · refine ⟨1,?_⟩
      change (1:tower)^ℓ = modularSlash g⁻¹ x / x
      rw [one_pow,fixed _ ((shiftedGammaOne p 1).inv_mem hg),div_self nx]
  change ∀ g : SL(2,ℤ), ∃ y : tower, y^ℓ = modularSlash g x / x
  intro g
  have h : g⁻¹ ∈ H := all ▸ Subgroup.mem_top _
  change ∃ y : tower, y^ℓ=modularSlash (g⁻¹)⁻¹ x/x at h
  simpa only [inv_inv] using h

/-- Steps 2 and 3 of Dj1 for an actual rational function. After dividing
the argument by p, every integral modular substitution has an ℓ-th power
as its quotient in the full arithmetic congruence tower. -/
theorem prime_slash_quotients {p ℓ : ℕ} [NeZero p] [Fact ℓ.Prime] (f : (x1FunctionField p)ˣ)
    (ord : HeckeRelation.OpenDivisible p ℓ f)
    (off : ∀ m>0, ¬p∣m → Fourier.pattern p ℓ (.ofMul f) m=0) :
    let x := towerDivide (NeZero.pos p) (Fourier.towerEmbedding p f.val).val
    ∀ g : SL(2,ℤ), ∃ y : tower, y^ℓ=modularSlash g x / x := by
  exact slash_quotients_of_translated_root f ((congruence_radicals_of_pattern p ℓ p (NeZero.pos p) f ord).2 off)

end OggCES.J1.PrincipalCharacter

