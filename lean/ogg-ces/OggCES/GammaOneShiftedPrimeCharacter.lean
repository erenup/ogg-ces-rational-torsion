import OggCES.GammaOneConjugationDefects

/-! # The shifted group at prime level and the character of a descended root -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open CongruenceSubgroup ModularGroup Matrix
open OggCES.J1.Dilation OggCES.J0.DyadicCohomology
open scoped MatrixGroups

/-- The integral lower unipotent and the translation already generate the
modular group. In particular Γ¹(p) together with T generates SL₂(ℤ). -/
theorem shifted_and_translation_generate {p : ℕ} (pos : 0 < p) :
    Subgroup.closure (insert T (shiftedGammaOne p 1 : Set SL(2,ℤ))) = ⊤ := by
  let H := Subgroup.closure (insert T (shiftedGammaOne p 1 : Set SL(2,ℤ)))
  let L := lowerShear (1:ℤ)
  have tl : T ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have low : L ∈ shiftedGammaOne p 1 := by
    apply (shifted_entries pos L).mpr
    change ((p:ℤ)*1) ∣ 1-1 ∧ ((p:ℤ)*1) ∣ 1-1 ∧ (1:ℤ) ∣ 1 ∧ (p:ℤ) ∣ 0
    simp
  have ll : L ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ low)
  have s : S ∈ H := by
    have e : T⁻¹ * L * T⁻¹ = S := by decide
    exact e ▸ H.mul_mem (H.mul_mem (H.inv_mem tl) ll) (H.inv_mem tl)
  change H=⊤
  rw [eq_top_iff,← SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
  rintro d (rfl|h)
  · exact s
  · exact Set.mem_singleton_iff.mp h ▸ tl

/-- Modulo Γ(p), every element of the shifted group has order dividing p. -/
theorem shifted_power_mem_principal {p : ℕ} (pos : 0 < p) (g : shiftedGammaOne p 1) :
    g.val^p ∈ Gamma p := by
  let π := OggCES.CDT.Ihara.reduction p
  obtain ⟨aa,dd,_,bb⟩ := (shifted_entries pos g.val).mp g.property
  have diag {x : ℤ} (hx : (p:ℤ)*1 ∣ x-1) : (x:ZMod p)=1 := by
    rw [mul_one] at hx
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
    simpa only [Int.cast_sub,Int.cast_one,sub_eq_zero] using e
  have za := diag aa
  have zd := diag dd
  have zb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr bb
  let w := -(g.val 1 0)
  have eqn : π g.val = π (S*T^w*S⁻¹) := by
    ext i j
    change (g.val i j : ZMod p) = (((S*T^w*S⁻¹).val i j:ℤ):ZMod p)
    rw [OggCES.CDT.Ihara.conjugate_T_entries]
    fin_cases i <;> fin_cases j <;> simp [w,za,zd,zb]
  have tr : (T^w)^p ∈ Gamma p := by
    rw [← zpow_natCast,← _root_.zpow_mul]
    simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma (p:ℤ) (w*p) (dvd_mul_left _ _)
  have conj := (Gamma_normal p).conj_mem _ tr S
  have pow : (S*T^w*S⁻¹)^p = S*(T^w)^p*S⁻¹ := (map_pow (MulAut.conj S) (T^w) p).symm
  change π (g.val^p)=1
  rw [map_pow,eqn,← map_pow,pow]
  exact Gamma_mem'.mp conj

private theorem principal_le_shifted_prime {p : ℕ} (large : 5 ≤ p) : Gamma p ≤ shiftedGammaOne p 1 := by
  simpa only [Nat.mul_one] using principal_le_shifted (M:=1) (by omega : 0<p)

/-- For ℓ≥5 with ℓ≠p the root character on Γ¹(p) is trivial as soon as
each conjugation difference on Γ(p) has a congruence period. -/
theorem shifted_character_trivial {p ℓ : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (prime : ℓ.Prime) (big : 5 ≤ ℓ) (different : ℓ≠p) {A : Type*} [CommGroup A]
    (χ : shiftedGammaOne p 1 →* A) (tors : ∀ g, (χ g)^ℓ=1)
    (period : ∀ d : SL(2,ℤ), ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t →
      conjugationDifference (χ.comp (Subgroup.inclusion (principal_le_shifted_prime large))) d k = 1) : χ=1 := by
  let f := χ.comp (Subgroup.inclusion (principal_le_shifted_prime large))
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) prime).mpr different.symm
  have ftors (k : Gamma p) : (f k)^ℓ=1 := tors _
  have inv := invariant_of_congruence_differences large cop f ftors period
  have trivial := invariant_large_prime_trivial (a:=1) large prime big f inv (by simpa only [pow_one] using ftors)
  apply DFunLike.ext
  intro g
  let k : Gamma p := ⟨g.val^p,shifted_power_mem_principal (by omega) g⟩
  have reduced : (χ g)^p=1 := by
    rw [← map_pow]
    exact DFunLike.congr_fun trivial k
  exact (pow_eq_one_iff_of_coprime cop).mp ⟨reduced,tors g⟩

end OggCES.J1.PrincipalCharacter

