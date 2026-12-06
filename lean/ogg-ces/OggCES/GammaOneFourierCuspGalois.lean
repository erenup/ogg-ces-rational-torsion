import OggCES.GammaOneFourierCuspPlaces
import OggCES.RationalCuspOrderOrbit

/-! # Galois action on the Fourier cusp places of X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier OggCES.J1.GoodHecke
open scoped MatrixGroups

variable (N : ℕ) [NeZero N]
local notation "K" => AlgebraicClosure ℚ
local notation "F" => x1FunctionFieldBar N
local notation "G" => arithmeticGalois (x1FunctionField N)

/-- The arithmetic automorphism in the coefficient field used by the full tower. -/
def fourierConjugate (σ : GaloisGroup) : algebraicConstants ≃ₐ[ℚ] algebraicConstants :=
  (fourierConstantEquiv.symm.trans σ).trans fourierConstantEquiv

private theorem coeff_at (x : F) (i : ℤ) :
    towerCoefficient (geometricEmbedding N x).val (i:ℚ) = fourierConstantEquiv (x.val.coeff i) := by
  apply Subtype.ext
  change (geometricEmbedding N x).val.val.coeff (i:ℚ) = _
  rw [geometricEmbedding_coefficients]
  let y := LaurentEquation.change algebraicConstants.val.toRingHom (coeffMap fourierConstantEquiv.toRingHom x.val)
  change (laurentAt one_pos y).coeff (i:ℚ) = _
  have at_i : (laurentAt one_pos y).coeff (i:ℚ) = y.coeff i := by
    simpa only [Nat.cast_one,div_one] using CDT.WeakFields.laurentAt_coeff_at one_pos y i
  rw [at_i]
  rfl

private theorem coeff_off (x : F) (q : ℚ) (off : ∀ i : ℤ, (i:ℚ) ≠ q) :
    towerCoefficient (geometricEmbedding N x).val q = 0 := by
  apply Subtype.ext
  change (geometricEmbedding N x).val.val.coeff q = 0
  rw [geometricEmbedding_coefficients]
  exact CDT.WeakFields.laurentAt_coeff_off one_pos _ (by simpa only [Nat.cast_one,div_one] using off)

/-- Geometric Galois conjugation on Laurent coefficients agrees with the
coefficient action in the full congruence function field. -/
theorem geometricEmbedding_galois (σ : GaloisGroup) (x : F) :
    (geometricEmbedding N (G σ • x)).val = towerGalois (fourierConjugate σ) (geometricEmbedding N x).val := by
  apply Subtype.ext
  apply HahnSeries.ext
  funext q
  change (towerCoefficient (geometricEmbedding N (G σ • x)).val q).val =
    (towerCoefficient (towerGalois (fourierConjugate σ) (geometricEmbedding N x).val) q).val
  apply congrArg Subtype.val
  rw [towerGalois_coeff]
  by_cases hit : ∃ i : ℤ, (i:ℚ) = q
  · obtain ⟨i,rfl⟩ := hit
    rw [coeff_at,coeff_at,coe_arithmeticGalois_smul]
    exact congrArg (fun a ↦ fourierConstantEquiv (σ a)) (fourierConstantEquiv.symm_apply_apply _).symm
  · have off : ∀ i : ℤ, (i:ℚ) ≠ q := fun _ h ↦ hit ⟨_,h⟩
    rw [coeff_off N _ _ off,coeff_off N _ _ off,map_zero]

private theorem integral_congr (x y : PuiseuxAmbient)
    (zeros : ∀ q, x.coeff q = 0 ↔ y.coeff q = 0) : 0 ≤ x.order ↔ 0 ≤ y.order := by
  rw [← HahnSeries.zero_le_orderTop_iff,← HahnSeries.zero_le_orderTop_iff,
    HahnSeries.le_orderTop_iff_forall,HahnSeries.le_orderTop_iff_forall]
  exact forall_congr' fun i ↦ forall_congr' fun _ ↦ zeros i

private theorem galois_integral (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : tower) :
    0 ≤ (towerGalois σ x).val.order ↔ 0 ≤ x.val.order := by
  apply integral_congr
  intro q
  change (towerCoefficient (towerGalois σ x) q).val = 0 ↔ (towerCoefficient x q).val = 0
  rw [towerGalois_coeff]
  exact ⟨fun h ↦ congrArg Subtype.val ((map_eq_zero σ).mp (Subtype.ext h)),
    fun h ↦ congrArg Subtype.val ((map_eq_zero σ).mpr (Subtype.ext h))⟩

/-- Conjugating a cusp by an arithmetic automorphism twists its matrix by
the diagonal cyclotomic character, for the actual geometric place. -/
theorem fourierCuspPlace_galois (σ : GaloisGroup) {g h : SL(2,ℤ)}
    (rel : determinantConjugate (levelDeterminant ⟨N,NeZero.pos N⟩ (fourierConjugate σ)) g h) :
    G σ • fourierCuspPlace N g = fourierCuspPlace N h := by
  apply Place.ext
  rw [SemilinearAut.smul_toValuationSubring]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,mem_fourierCuspPlace,mem_fourierCuspPlace]
  let y := (G σ)⁻¹ • x
  let f := (geometricEmbedding N y).val
  have mem : f ∈ principalFixed ⟨N,NeZero.pos N⟩ := by
    intro a ha
    obtain ⟨b,_,c,d⟩ := Gamma_mem.mp ha
    exact (geometricEmbedding N y).property a ((Gamma1_mem N a).mpr ⟨b,d,c⟩)
  have inv : towerGalois (fourierConjugate σ) f = (geometricEmbedding N x).val := by
    rw [show f = (geometricEmbedding N y).val from rfl,← geometricEmbedding_galois]
    change (geometricEmbedding N (G σ • (G σ)⁻¹ • x)).val = _
    rw [smul_inv_smul]
  have recip := full_reciprocity_at_level (fourierConjugate σ) rel mem
  rw [inv] at recip
  change 0 ≤ (modularSlash g f).val.order ↔ 0 ≤ (modularSlash h (geometricEmbedding N x).val).val.order
  rw [← recip]
  exact (galois_integral _ _).symm

/-- Every unit residue occurs as the determinant of an automorphism on the
geometric Fourier coefficients. -/
theorem exists_fourier_determinant (u : (ZMod N)ˣ) :
    ∃ σ : GaloisGroup, levelDeterminant ⟨N,NeZero.pos N⟩ (fourierConjugate σ) = u := by
  obtain ⟨τ,hτ⟩ := RationalUnit.determinant_surjective ⟨N,NeZero.pos N⟩ u
  refine ⟨(fourierConstantEquiv.trans τ).trans fourierConstantEquiv.symm,?_⟩
  have e : fourierConjugate ((fourierConstantEquiv.trans τ).trans fourierConstantEquiv.symm) = τ := by
    ext a
    simp [fourierConjugate]
  rw [e,hτ]

end OggCES.J1.Cuspidal

