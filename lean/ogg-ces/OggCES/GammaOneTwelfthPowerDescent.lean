import OggCES.CuspRootPower
import OggCES.GammaOnePrimeSupportedRadical

/-! # Twelfth powers of prime-level meromorphic radicals -/

noncomputable section

namespace OggCES.J1.PrincipalCharacter

open ModularCurve CongruenceSubgroup UpperHalfPlane Filter Function
open OggCES.J0 CongruenceFourier OggCES.J1.Dilation OggCES.J1.Cuspidal
open scoped MatrixGroups Topology

/-- After descent to Γ(p), invariant characters have exponent dividing twelve.
The additional quotient of Γ¹(p) by Γ(p) has exponent p, coprime to n. -/
theorem shifted_character_pow_twelve {p n : ℕ} [Fact p.Prime] (large : 5 ≤ p) (cop : p.Coprime n)
    {A : Type*} [CommGroup A] (incl : Gamma p ≤ shiftedGammaOne p 1)
    (χ : shiftedGammaOne p 1 →* A) (tors : ∀ g, (χ g)^n=1)
    (periods : ∀ d : SL(2,ℤ), ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t →
      conjugationDifference (χ.comp (Subgroup.inclusion incl)) d k = 1)
    (g : shiftedGammaOne p 1) : (χ g)^12 = 1 := by
  let φ := χ.comp (Subgroup.inclusion incl)
  have inv := invariant_of_congruence_differences large cop φ (fun k ↦ tors _) periods
  let k : Gamma p := ⟨g.val^p, shifted_power_mem_principal (by omega) g⟩
  have power : (χ g)^p = φ k := (map_pow χ g p).symm
  apply (pow_eq_one_iff_of_coprime cop).mp
  constructor
  · rw [pow_right_comm, power]
    exact invariant_pow_twelve large φ inv k
  · rw [pow_right_comm, tors, one_pow]

/-- For a degree 12*n radical, a congruence radical of its translation
quotient suffices to descend the n-th root to the original rational field. -/
theorem rational_factor_of_translated_twelfth_root {p n : ℕ} [Fact p.Prime]
    (large : 5 ≤ p) (pos : 0 < n) (cop : p.Coprime (12*n)) (f : (x1FunctionField p)ˣ)
    (ord : HeckeRelation.OpenDivisible p (12*n) f)
    (translated : ∃ v : tower, v^(12*n) = rationalShift (NeZero.pos p) (Fourier.towerEmbedding p f.val).val /
      (Fourier.towerEmbedding p f.val).val) :
    ∃ h : (x1FunctionField p)ˣ, ∃ c : ℚ, c ≠ 0 ∧ f.val = (c : x1FunctionField p)*h.val^n := by
  let hp := NeZero.pos p
  let m := 12*n
  have hm : 0 < m := Nat.mul_pos (by decide) pos
  let Γ := shiftedGammaOne p 1
  let j := (towerRepresentative (Fourier.towerEmbedding p f.val).val).divide hp
  obtain ⟨R, nz, fixed, quotients, normal, power, nonzero⟩ := divided_data_of_translated_root hm f ord translated
  let S := fun w : ℂ ↦ R.root (w/p)
  have incl : Gamma p ≤ Γ := by
    simpa only [Nat.mul_one] using principal_le_shifted (M:=1) hp
  obtain ⟨χ, law, _, _⟩ := meromorphicRoot_character (Γ:=Γ) hm normal
    (fun _ ↦ Filter.EventuallyEq.rfl : ∀ z : ℍ, S^m =ᶠ[𝓝[≠] (z:ℂ)] S^m)
    nonzero (fun g ↦ meromorphic_power_invariant j S normal power g.val (fixed _ g.property))
  have tors (g : Γ) : (χ g)^m = 1 := Subtype.ext ((mem_rootsOfUnity m _).mp (χ g).property)
  have periods (d : SL(2,ℤ)) : ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t →
      conjugationDifference (χ.comp (Subgroup.inclusion incl)) d k = 1 := by
    obtain ⟨y,hy⟩ := quotients d
    have hy' : (towerRepresentative y).value^m = modularSlash d j.value / j.value := by
      rw [representative_value, hy]
    exact root_character_has_period hm j (towerRepresentative y) d nz hy' S normal power nonzero _
      (fun k ↦ law (Subgroup.inclusion incl k))
  have invariant (g : Γ) (z : ℍ) : (S ((g.val • z : ℍ):ℂ))^12 = (S z)^12 := by
    have kill := shifted_character_pow_twelve large cop incl χ tors periods g
    have scalar : ((χ g).val : ℂ)^12 = 1 := congrArg (fun u : rootsOfUnity m ℂ ↦ (u.val : ℂ)) kill
    dsimp only [S]
    rw [law g z, mul_pow, scalar, one_mul]
  apply Fourier.rational_factor_of_invariant_root pos f R.powFactor
  intro g hg z
  have upper : g ∈ Gamma1 (p*1) := by simpa only [Nat.mul_one] using hg
  obtain ⟨h, ⟨_,rel⟩, _⟩ := dilation_existsUnique hp g (Gamma1_in_Gamma0 _ upper)
  have e := invariant (⟨h,g,upper,rel⟩ : Γ) (dilatePoint p hp z)
  change S ((h • dilatePoint p hp z : ℍ):ℂ)^12 = _ at e
  rw [← OggCES.CDT.Ihara.dilation_smul hp rel] at e
  change R.root ((dividePoint hp (dilatePoint p hp (g • z)) : ℍ):ℂ)^12 =
    R.root ((dividePoint hp (dilatePoint p hp z) : ℍ):ℂ)^12 at e
  change R.root ((g • z : ℍ):ℂ)^12 = R.root (z:ℂ)^12
  simpa only [divide_dilatePoint] using e

end OggCES.J1.PrincipalCharacter
