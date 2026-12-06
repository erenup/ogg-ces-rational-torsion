import OggCES.SupportedFiniteDeterminant
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.PrimitiveElement

/-! A finite joint orbit of genuine Fourier functions admits a single
finite Galois number field for all of its infinitely many coefficients. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier.FiniteArithmeticSupport
open Function
variable (S : FiniteArithmeticSupport)

private theorem coefficient_separates {x y : orbitTower} (h : x ≠ y) :
    ∃ q : ℚ, orbitCoefficient x q ≠ orbitCoefficient y q := by
  by_contra! e
  exact h (Subtype.ext (HahnSeries.ext (funext fun q ↦ congrArg Subtype.val (e q))))

theorem common_coefficient_field (extra : Finset algebraicConstants) :
    ∃ C : FiniteGaloisIntermediateField ℚ algebraicConstants,
      (∀ a ∈ extra, a ∈ C.toIntermediateField) ∧
      ∀ x ∈ S.points, ∀ q : ℚ, orbitCoefficient x q ∈ C.toIntermediateField := by
  classical
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
  let _ : Fintype S.points := S.finite.fintype
  let I := {p : S.points × S.points // p.1 ≠ p.2}
  let q (p : I) := (coefficient_separates (show p.val.1.val ≠ p.val.2.val from
    fun e ↦ p.property (Subtype.ext e))).choose
  let T : Finset algebraicConstants := Finset.univ.image (fun p : I ↦ orbitCoefficient p.val.1.val (q p))
  let C := FiniteGaloisIntermediateField.adjoin ℚ ((extra ∪ T : Finset algebraicConstants) : Set algebraicConstants)
  have includes : ((extra ∪ T : Finset algebraicConstants) : Set algebraicConstants) ⊆ C.toIntermediateField :=
    fun _ hx ↦ IntermediateField.le_normalClosure (IntermediateField.adjoin ℚ _) (IntermediateField.subset_adjoin ℚ _ hx)
  refine ⟨C,fun a ha ↦ includes (Finset.mem_union_left _ ha),?_⟩
  intro x hx n
  suffices orbitCoefficient x n ∈ Set.range (algebraMap C algebraicConstants) from
    (by obtain ⟨v,e⟩ := this; exact e ▸ v.property)
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C) _).mpr
  intro σ
  let τ := σ.restrictScalars ℚ
  let v : S.points := ⟨x,hx⟩
  let w : S.points := ⟨orbitGalois τ x,S.arith τ hx⟩
  have e : v = w := by
    by_contra ne
    let p : I := ⟨(v,w),ne⟩
    have hc : orbitCoefficient x (q p) ∈ C.toIntermediateField :=
      includes (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
    have fix : τ (orbitCoefficient x (q p)) = orbitCoefficient x (q p) :=
      σ.commutes (⟨_,hc⟩ : C)
    exact (coefficient_separates (show p.val.1.val ≠ p.val.2.val from
      fun eqn ↦ p.property (Subtype.ext eqn))).choose_spec ((orbitGalois_coeff τ x (q p)).trans fix).symm
  exact (orbitGalois_coeff τ x n).symm.trans (congrArg (fun j : S.points ↦ orbitCoefficient j.val n) e.symm)

end OggCES.J0.CongruenceFourier.FiniteArithmeticSupport
