import OggCES.GammaOneRootCharacterPeriods
import OggCES.GammaOnePrimeSlashQuotients

/-! # Invariance of the meromorphic radical in prime-level descent -/

noncomputable section

namespace OggCES.J1.PrincipalCharacter

open ModularCurve CongruenceSubgroup ModularForm UpperHalfPlane Filter Function
open OggCES.J0 CongruenceFourier OggCES.J1.Dilation OggCES.J1.Cuspidal
open scoped MatrixGroups Topology

/-- The normalised power of an analytic radical inherits every symmetry
of its radicand in the arithmetic function field, including at its poles. -/
theorem meromorphic_power_invariant {n : ℕ} (i : TowerGenerator) (R : ℂ → ℂ)
    (normal : MeromorphicNFOn R {z | 0 < z.im})
    (power : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z : ℂ)] i.f ∘ ofComplex)
    (g : SL(2,ℤ)) (fix : modularSlash g i.value = i.value) (z : ℍ) :
    (R^n : ℂ → ℂ) ((g • z : ℍ) : ℂ) = (R^n : ℂ → ℂ) z := by
  have nf : MeromorphicNFOn (R^n) {z | 0 < z.im} := by
    simpa only [zpow_natCast] using normal.zpow (n := (n : ℤ))
  apply meromorphicRoot_invariant_of_germs nf g _ z
  intro v
  have eqn := congrArg (interiorGerm v) fix
  rw [modularSlash_value, interiorGerm_generator, interiorGerm_generator] at eqn
  have eqGerm := Germ.coe_eq.mp (congrArg Subtype.val eqn)
  filter_upwards [(meromorphicRootMobius_punctured g v).eventually (power (g • v)),
    power v, eqGerm] with t translated ordinary agree
  change R (meromorphicRootMobius g t)^n = R t^n
  change R (meromorphicRootMobius g t)^n = i.f (ofComplex (meromorphicRootMobius g t)) at translated
  change R t^n = i.f (ofComplex t) at ordinary
  change (i.slash g).f (ofComplex t) = i.f (ofComplex t) at agree
  rw [translated, ordinary]
  simpa only [meromorphicRootMobius, ofComplex_apply, TowerGenerator.slash_f,
    SL_slash_apply, neg_zero, zpow_zero, mul_one] using agree

/-- For distinct primes p, ℓ at least five, a radical on the upper half-plane
is invariant under Γ¹(p) if its ℓ-th power is invariant there and each of
the latter's slash quotients has a radical in the congruence tower. -/
theorem shifted_root_invariant {p ℓ : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (prime : ℓ.Prime) (big : 5 ≤ ℓ) (different : ℓ ≠ p) (i : TowerGenerator)
    (nz : i.value ≠ 0) (fixed : i.value ∈ slashFixed (shiftedGammaOne p 1))
    (quotients : ∀ d : SL(2,ℤ), ∃ y : tower, y^ℓ = modularSlash d i.value / i.value)
    (R : ℂ → ℂ) (normal : MeromorphicNFOn R {z | 0 < z.im})
    (power : ∀ z : ℍ, R^ℓ =ᶠ[𝓝[≠] (z : ℂ)] i.f ∘ ofComplex)
    (nonzero : ∃ z : ℍ, R z ≠ 0) :
    ∀ g ∈ shiftedGammaOne p 1, ∀ z : ℍ, R ((g • z : ℍ) : ℂ) = R z := by
  let Γ := shiftedGammaOne p 1
  obtain ⟨χ, law, _, _⟩ := meromorphicRoot_character (Γ := Γ) prime.pos normal
    (fun _ ↦ Filter.EventuallyEq.rfl : ∀ z : ℍ, R^ℓ =ᶠ[𝓝[≠] (z : ℂ)] R^ℓ)
    nonzero (fun g ↦ meromorphic_power_invariant i R normal power g.val (fixed _ g.property))
  have incl : Gamma p ≤ Γ := by
    simpa only [Nat.mul_one] using principal_le_shifted (M := 1) (by omega : 0 < p)
  have tors (g : Γ) : (χ g)^ℓ = 1 := Subtype.ext ((mem_rootsOfUnity ℓ _).mp (χ g).property)
  have periods (d : SL(2,ℤ)) : ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t →
      conjugationDifference (χ.comp (Subgroup.inclusion incl)) d k = 1 := by
    obtain ⟨y, hy⟩ := quotients d
    have hy' : (towerRepresentative y).value^ℓ = modularSlash d i.value / i.value := by
      rw [representative_value, hy]
    exact root_character_has_period prime.pos i (towerRepresentative y) d nz hy'
      R normal power nonzero _ (fun k ↦ law (Subgroup.inclusion incl k))
  have trivial := shifted_character_trivial large prime big different χ tors periods
  intro g hg z
  simpa only [trivial, MonoidHom.one_apply, Subgroup.coe_one, Units.val_one, one_mul]
    using law (⟨g,hg⟩ : Γ) z

/-- Analytic descent in Dj1. For an actual rational function on X₁(p) with
open divisor divisible by ℓ and Fourier pattern supported on pℕ, the divided
radicand has an ℓ-th root invariant under the entire shifted subgroup. -/
theorem prime_supported_analytic_root {p ℓ : ℕ} [NeZero p] [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (big : 5 ≤ ℓ) (different : ℓ ≠ p) (f : (x1FunctionField p)ˣ)
    (ord : HeckeRelation.OpenDivisible p ℓ f)
    (off : ∀ m>0, ¬p∣m → Fourier.pattern p ℓ (.ofMul f) m=0) :
    let x := towerDivide (NeZero.pos p) (Fourier.towerEmbedding p f.val).val
    ∃ R : PadicDisc.CuspRoot ℓ ((towerRepresentative x).f ∘ ofComplex),
      ∀ g ∈ shiftedGammaOne p 1, ∀ z : ℍ, R.root ((g • z : ℍ) : ℂ) = R.root z := by
  let a := (Fourier.towerEmbedding p f.val).val
  let x := towerDivide (NeZero.pos p) a
  have na : a ≠ 0 := (map_ne_zero ((slashFixed (Gamma1 p)).subtype.comp
    (Fourier.towerEmbedding p))).mpr f.ne_zero
  have nx : x ≠ 0 := (map_ne_zero _).mpr na
  have orders := interior_orders_of_geometric p ℓ f.val ord
  obtain ⟨R⟩ := cuspRoot_of_tower_orders (Fact.out : ℓ.Prime).pos x nx (fun z ↦ by
    change (ℓ : ℤ) ∣ -WithZero.log (towerValuation z (towerDivide (NeZero.pos p) a))
    rw [towerValuation_divide]
    exact orders _)
  refine ⟨R, shifted_root_invariant large Fact.out big different _ ?_ ?_ ?_ R.root R.normal R.power R.nonzero⟩
  · simpa only [representative_value] using nx
  · rw [representative_value]
    apply divided_shifted_invariant
    simpa only [Nat.mul_one] using (Fourier.towerEmbedding p f.val).property
  · simpa only [representative_value] using prime_slash_quotients f ord off

end OggCES.J1.PrincipalCharacter

