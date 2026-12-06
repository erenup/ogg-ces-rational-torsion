import OggCES.AtkinLehnerField

/-! The good-prime involution interchanges the two maps to the lower level. -/

section
noncomputable section

namespace OggCES.J0.AtkinLehner

open HeckeBranches

variable {N r : ℕ} [Fact r.Prime] (hn : 0 < N) (cop : r.Coprime N)

local notation "hb" => (level_pos r hn)
local notation "hp" => (Fact.out (p := r.Prime))
local notation "D" => (Degeneracy.inclusion hn.ne' (Nat.ne_of_gt (level_pos r hn)) (Nat.Prime.ne_zero hp) (dvd_refl (r*N)))
local notation "F" => (Forgetful.inclusion hn.ne' (Nat.ne_of_gt (level_pos r hn)) (dvd_mul_left N r))

theorem forget_first : F (first hn) = first hb :=
  RingHom.congr_fun (Forgetful.polynomial_compat hn.ne' (hb).ne' (dvd_mul_left N r)) Polynomial.X

theorem forget_second : F (second hn) = nCoord hn := rfl

theorem after_forget : (transform hn cop).comp F = D := by
  apply field_ext hn
  · rw [RingHom.comp_apply,forget_first,transform_first,BadHecke.dilation_first]
    rfl
  · rw [RingHom.comp_apply,forget_second,transform_n,BadHecke.dilation_second]

theorem after_dilation : (transform hn cop).comp D = F := by
  apply field_ext hn
  · change transform hn cop (D (first hn)) = F (first hn)
    rw [forget_first,show D (first hn) = rCoord hn from BadHecke.dilation_first hn,transform_r]
  · rw [RingHom.comp_apply,BadHecke.dilation_second,transform_second,forget_second]

end OggCES.J0.AtkinLehner
