import OggCES.GammaOneLevelPrimeCharacterTransfer
import OggCES.GammaOnePrimeSupportedRadical
import OggCES.CDTKummerPrincipalActions

/-! # A congruence radical for functions supported at multiples of their level -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open ModularCurve CongruenceSubgroup UpperHalfPlane Filter Function
open OggCES.J0 CongruenceFourier OggCES.J1.Dilation OggCES.J1.Cuspidal
open scoped MatrixGroups Topology

/-- At the characteristic of the level, a congruence radical of the
translation quotient gives a congruence radical of the original function,
for any p-power degree. -/
theorem level_prime_power_radical_of_translation {p a : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (f : (x1FunctionField p)ˣ) (ord : HeckeRelation.OpenDivisible p (p^a) f)
    (translated : ∃ v : tower, v^(p^a) = rationalShift (Fact.out : p.Prime).pos
      (Fourier.towerEmbedding p f.val).val / (Fourier.towerEmbedding p f.val).val) :
    ∃ y : tower, y^(p^a) = (Fourier.towerEmbedding p f.val).val := by
  let hp := (Fact.out : p.Prime).pos
  have hn : 0 < p^a := pow_pos hp _
  let x := (Fourier.towerEmbedding p f.val).val
  let j := (towerRepresentative x).divide hp
  obtain ⟨R,nz,fixed,quotients,normal,power,nonzero⟩ := divided_data_of_translated_root hn f ord translated
  let S := fun w : ℂ ↦ R.root (w/p)
  let H := shiftedGammaOne p 1
  have incl : Gamma p ≤ H := by simpa only [Nat.mul_one] using principal_le_shifted (M:=1) hp
  have index : H.index = p^2-1 := shifted_prime_index large
  have pos : 1 ≤ p^2 := pow_pos hp 2
  have cop : p.Coprime H.index := by
    rw [index,(Fact.out : p.Prime).coprime_iff_not_dvd]
    intro bad
    have h := (ZMod.natCast_eq_zero_iff (p^2-1) p).mpr bad
    simp [Nat.cast_sub pos] at h
  let _ : H.FiniteIndex := ⟨by intro hz; rw [hz,Nat.coprime_zero_right] at cop; omega⟩
  obtain ⟨χ,law,_,_⟩ := meromorphicRoot_character (Γ:=H) hn normal
    (fun _ ↦ Filter.EventuallyEq.rfl : ∀ z : ℍ, S^(p^a) =ᶠ[𝓝[≠] (z:ℂ)] S^(p^a))
    nonzero (fun g ↦ meromorphic_power_invariant j S normal power g.val (fixed _ g.property))
  have periods (d : SL(2,ℤ)) : ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t →
      conjugationDifference (χ.comp (Subgroup.inclusion incl)) d k = 1 := by
    obtain ⟨y,hy⟩ := quotients d
    have raised : (towerRepresentative y).value^(p^a) = modularSlash d j.value/j.value := by
      rw [representative_value,hy]
    exact root_character_has_period hn j (towerRepresentative y) d nz raised S normal power nonzero
      _ (fun k ↦ law (Subgroup.inclusion incl k))
  obtain ⟨t,ht,deep⟩ := level_prime_period_of_differences large H incl cop χ periods
  have fix (g : SL(2,ℤ)) (hg : g ∈ Gamma (p*t)) (z : ℍ) : S ((g • z : ℍ):ℂ) = S z := by
    let k : Gamma p := ⟨g,TraceCongruence.gamma_anti (dvd_mul_right p t) hg⟩
    have one := deep k (TraceCongruence.gamma_anti (dvd_mul_left t p) hg)
    have e := law (Subgroup.inclusion incl k) z
    rw [one] at e
    change S ((g • z : ℍ):ℂ) = (1:ℂ)*S z at e
    exact e.trans (one_mul _)
  apply tower_power_of_cusp_root x R
  apply Fourier.cusp_root_in_field_of_period hn (Nat.mul_pos (Nat.mul_pos hp ht) hp) f R
  intro g hg z
  obtain ⟨h,hh,rel⟩ := OggCES.CDT.WeakFields.PrincipalActions.dilation_pair hp hg
  have e := fix h hh (dilatePoint p hp z)
  rw [← OggCES.CDT.Ihara.dilation_smul hp rel] at e
  change R.root ((dividePoint hp (dilatePoint p hp (g • z)) : ℍ):ℂ) =
    R.root ((dividePoint hp (dilatePoint p hp z) : ℍ):ℂ) at e
  simpa only [divide_dilatePoint] using e

/-- At prime level p≥5 a p-divisible open divisor and a Fourier pattern
supported on pℕ give a p-th root in the full congruence tower. -/
theorem prime_supported_level_tower_radical {p : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (f : (x1FunctionField p)ˣ) (ord : HeckeRelation.OpenDivisible p p f)
    (off : ∀ m>0, ¬p∣m → Fourier.pattern p p (.ofMul f) m=0) :
    ∃ y : tower, y^p = (Fourier.towerEmbedding p f.val).val := by
  have trans := (congruence_radicals_of_pattern p p p (Fact.out : p.Prime).pos f ord).2 off
  simpa only [pow_one] using level_prime_power_radical_of_translation (a:=1) large f
    (by simpa only [pow_one] using ord) (by simpa only [pow_one] using trans)

end OggCES.J1.PrincipalCharacter

