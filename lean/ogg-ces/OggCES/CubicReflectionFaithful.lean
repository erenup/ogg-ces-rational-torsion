import OggCES.CubicDescentDiagonal
import OggCES.CubicTranslationCharacter

/-! # Reflection detects the translation character on the index-three quotient -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CubicCharacter CongruenceFourier CongruenceSubgroup ModularGroup

/-- On characters satisfying the reflection law of c_T, the product with the
reflected character is injective. Conjugation by T has order dividing three
on characters, whereas inversion has order dividing two. -/
theorem symmetricPart_faithful {M : ℕ} (three : 3 ∣ M) (χ ψ : descentSubgroup M 3 →* MuThree)
    (hx : ∀ k, χ (reflect M k) = χ (conjugate three (translation M) k))
    (hy : ∀ k, ψ (reflect M k) = ψ (conjugate three (translation M) k))
    (h : symmetricPart χ = symmetricPart ψ) : χ = ψ := by
  let c := conjugate three (translation M)
  let θ := χ/ψ
  have inv (k : descentSubgroup M 3) : θ (c k) = (θ k)⁻¹ := by
    have val := DFunLike.congr_fun h k
    change χ k * χ (reflect M k) = ψ k * ψ (reflect M k) at val
    rw [hx,hy] at val
    have e : θ k * θ (c k) = 1 := by
      change (χ k/ψ k)*(χ (c k)/ψ (c k)) = 1
      rw [div_mul_div_comm, val, div_self']
    exact eq_inv_of_mul_eq_one_right e
  let t : descentSubgroup M 3 := ⟨T^3, translation_cube_mem M⟩
  have cube (k : descentSubgroup M 3) : c (c (c k)) = t*k*t⁻¹ := by
    apply Subtype.ext
    change T*(T*(T*k.val*T⁻¹)*T⁻¹)*T⁻¹ = T^3*k.val*(T^3)⁻¹
    simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
  apply MonoidHom.ext
  intro k
  have roundTrip : θ k = (θ k)⁻¹ := by
    calc θ k = θ (t*k*t⁻¹) := by rw [map_mul, map_mul, map_inv, mul_comm (θ t) (θ k), mul_assoc, mul_inv_cancel, mul_one]
         _ = θ (c (c (c k))) := congrArg θ (cube k).symm
         _ = (θ k)⁻¹ := by rw [inv (c (c k)),inv (c k),inv k,inv_inv]
  have sq : θ k*θ k = 1 := (congrArg (· * θ k) roundTrip).trans (inv_mul_cancel _)
  have cu : θ k*θ k*θ k = 1 := by simpa only [pow_succ, pow_zero, one_mul] using muThree_pow (θ k)
  rw [sq,one_mul] at cu
  exact div_eq_one.mp cu

end OggCES.J0.CubicDescent

