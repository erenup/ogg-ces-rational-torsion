import OggCES.GammaOneScalarExtension
import OggCES.CongruenceFixedDegree

/-! # Comparing the dimensions of the two Γ₁(N) function fields -/

noncomputable section
namespace OggCES.J1.Fourier

open OggCES.J0 ModularCurve CongruenceSubgroup CongruenceFourier
open scoped MatrixGroups

/-- Both ambient fields contain exactly the same copy of the rational function
field in j over the algebraic constants. Equal degrees force equality. -/
theorem scalarImage_eq_of_degree (N : ℕ) [NeZero N]
    (degree : jLine.relfinrank (scalarField N) =
      (Gamma1 N ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))).index) :
    (slashFixed (Gamma1 N)).map tower.subtype = scalarImage N := by
  let H := Gamma1 N ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))
  let S := (slashFixed (Gamma1 N)).map tower.subtype
  have incl : scalarImage N ≤ S := scalarImage_le_slashFixed N
  have base : algebraicJField ≤ scalarImage N := by
    rw [← jLine_image]
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,jLine_le_scalarField N hv,rfl⟩
  have up : algebraicJField.relfinrank S = H.index := by
    rw [← levelOne_fixed_field]
    change ((slashFixed ⊤).map tower.subtype).relfinrank ((slashFixed (Gamma1 N)).map tower.subtype) = _
    rw [Subfield.relfinrank_map_map]
    exact gammaOne_fixed_degree ⟨N,NeZero.pos N⟩
  have down : algebraicJField.relfinrank (scalarImage N) = H.index := by
    rw [← jLine_image, scalarImage, Subfield.relfinrank_map_map]
    exact degree
  have mult := Subfield.relfinrank_mul_relfinrank base incl
  rw [up, down] at mult
  have finite : H.FiniteIndex := Subgroup.finiteIndex_of_le (show Gamma1 N ≤ H from le_sup_left)
  have pos := Nat.pos_of_ne_zero finite.index_ne_zero
  have one : (scalarImage N).relfinrank S = 1 :=
    Nat.eq_of_mul_eq_mul_left pos (mult.trans (Nat.mul_one _).symm)
  exact le_antisymm (Subfield.relfinrank_eq_one_iff.mp one) incl

end OggCES.J1.Fourier

