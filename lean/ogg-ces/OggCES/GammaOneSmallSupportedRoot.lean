import OggCES.GammaOnePrincipalRootPeriod
import OggCES.GammaOnePrimeSupportedRadical
import OggCES.CDTKummerPrincipalActions

/-! # Congruence of the original root at the two exceptional exponents of Dj1 -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open ModularCurve CongruenceSubgroup UpperHalfPlane Filter Function
open OggCES.J0 CongruenceFourier OggCES.J1.Dilation OggCES.J1.Cuspidal
open scoped MatrixGroups Topology

/-- At a prime level p≥5 a root of exponent two or three with pattern
supported on pℕ already lies in the full congruence tower. In the divided
coordinate its modular character is trivial on Γ(pℓ). -/
theorem prime_supported_small_tower_radical {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (small : ℓ=2 ∨ ℓ=3) (f : (x1FunctionField p)ˣ)
    (ord : HeckeRelation.OpenDivisible p ℓ f)
    (off : ∀ n>0, ¬p∣n → Fourier.pattern p ℓ (.ofMul f) n=0) :
    ∃ y : tower, y^ℓ = (Fourier.towerEmbedding p f.val).val := by
  let hp := (Fact.out : p.Prime).pos
  let pos := (Fact.out : ℓ.Prime).pos
  let a := (Fourier.towerEmbedding p f.val).val
  let j := (towerRepresentative a).divide hp
  obtain ⟨R, nz, fixed, quotients, normal, power, nonzero⟩ := prime_supported_divided_data f ord off
  let S := fun w : ℂ ↦ R.root (w/p)
  have incl : Gamma p ≤ shiftedGammaOne p 1 := by
    simpa only [Nat.mul_one] using principal_le_shifted (M:=1) hp
  obtain ⟨χ, law, _, _⟩ := meromorphicRoot_character (Γ:=Gamma p) pos normal
    (fun _ ↦ Filter.EventuallyEq.rfl : ∀ z : ℍ, S^ℓ =ᶠ[𝓝[≠] (z:ℂ)] S^ℓ)
    nonzero (fun g ↦ meromorphic_power_invariant j S normal power g.val (fixed _ (incl g.property)))
  have periods (d : SL(2,ℤ)) : ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t →
      conjugationDifference χ d k = 1 := by
    obtain ⟨y, hy⟩ := quotients d
    have raised : (towerRepresentative y).value^ℓ = modularSlash d j.value/j.value := by
      rw [representative_value, hy]
    exact root_character_has_period pos j (towerRepresentative y) d nz raised S normal power nonzero χ law
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).mpr (by rcases small with rfl|rfl <;> omega)
  have fix (g : SL(2,ℤ)) (hg : g ∈ Gamma (p*ℓ)) (z : ℍ) : S ((g • z : ℍ):ℂ) = S z := by
    let k : Gamma p := ⟨g, TraceCongruence.gamma_anti (dvd_mul_right p ℓ) hg⟩
    have one := small_period_of_differences large small cop χ periods k hg
    simpa only [one, Subgroup.coe_one, Units.val_one, one_mul] using law k z
  apply tower_power_of_cusp_root a R
  apply Fourier.cusp_root_in_field_of_period pos (Nat.mul_pos (Nat.mul_pos hp pos) hp) f R
  intro g hg z
  obtain ⟨h, hh, rel⟩ := OggCES.CDT.WeakFields.PrincipalActions.dilation_pair hp hg
  have e := fix h hh (dilatePoint p hp z)
  rw [← OggCES.CDT.Ihara.dilation_smul hp rel] at e
  change R.root ((dividePoint hp (dilatePoint p hp (g • z)) : ℍ):ℂ) =
    R.root ((dividePoint hp (dilatePoint p hp z) : ℍ):ℂ) at e
  simpa only [divide_dilatePoint] using e

end OggCES.J1.PrincipalCharacter
