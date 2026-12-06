import OggCES.FrickeDegeneracy

/-! The matrix of the partial Atkin–Lehner involution above a good prime,
and its effect on the four j-coordinates. -/

section
noncomputable section

namespace OggCES.J0.AtkinLehner

open Matrix UpperHalfPlane GoodHecke HeckeBranches
open scoped MatrixGroups

variable {N r : ℕ} [Fact r.Prime] (hn : 0 < N) (cop : r.Coprime N)

abbrev bezoutLeft : ℤ := (bezout cop).val.1
local notation "t" => bezoutLeft cop
abbrev bezoutRight : ℤ := (bezout cop).val.2
local notation "u" => bezoutRight cop
local notation "hp" => (Fact.out (p := r.Prime))
local notation "hb" => (level_pos r hn)

def matrix : SL(2,ℤ) := ⟨!![u,t;N,r],by
  rw [Matrix.det_fin_two_of]
  dsimp only [bezoutLeft,bezoutRight]
  linear_combination (bezout cop).property⟩

def point (z : ℍ) : ℍ := matrix cop • dilatePoint r (hp).pos z

theorem first_value (z : ℍ) : analyticJ (point cop z) = analyticJ (dilatePoint r (hp).pos z) :=
  analyticJ_invariant _ _

private theorem point_coe (z : ℍ) :
    (point cop z : ℂ) = ((u:ℂ)*((r:ℂ)*z) + (t:ℂ)) / ((N:ℂ)*((r:ℂ)*z)+r) := by
  rw [point,coe_specialLinearGroup_apply]
  simp [matrix,dilatePoint]

theorem r_value (z : ℍ) : analyticJ (dilatePoint r (hp).pos (point cop z)) = analyticJ z := by
  let g : SL(2,ℤ) := ⟨!![(r:ℤ)*u,t;N,1],by
    rw [Matrix.det_fin_two_of]
    dsimp only [bezoutLeft,bezoutRight]
    linear_combination (bezout cop).property⟩
  have e : dilatePoint r (hp).pos (point cop z) = g • z := by
    apply UpperHalfPlane.ext
    change (r:ℂ)*(point cop z:ℂ) = _
    rw [point_coe,coe_specialLinearGroup_apply]
    have nz : (r:ℂ) ≠ 0 := by exact_mod_cast (hp).ne_zero
    simp [g]
    rw [show (N:ℂ)*((r:ℂ)*(z:ℂ))+r = r*((N:ℂ)*z+1) by ring,mul_div_assoc',mul_div_mul_left _ _ nz]
    ring
  rw [e,analyticJ_invariant]

theorem n_value (z : ℍ) : analyticJ (dilatePoint N hn (point cop z)) = analyticJ (dilatePoint (r*N) hb z) := by
  let g : SL(2,ℤ) := ⟨!![u,(N:ℤ)*t;1,r],by
    rw [Matrix.det_fin_two_of]
    dsimp only [bezoutLeft,bezoutRight]
    linear_combination (bezout cop).property⟩
  have e : dilatePoint N hn (point cop z) = g • dilatePoint (r*N) hb z := by
    apply UpperHalfPlane.ext
    change (N:ℂ)*(point cop z:ℂ) = _
    rw [point_coe,coe_specialLinearGroup_apply]
    change _ = ((((u:ℂ)*(((r*N:ℕ):ℂ)*z) + ((N*t:ℤ):ℂ)) / (((1:ℤ):ℂ)*(((r*N:ℕ):ℂ)*z)+r)))
    push_cast
    rw [mul_div_assoc']
    congr 1 <;> ring
  rw [e,analyticJ_invariant]

theorem second_value (z : ℍ) : analyticJ (dilatePoint (r*N) hb (point cop z)) = analyticJ (dilatePoint N hn z) := by
  let g : SL(2,ℤ) := ⟨!![(r:ℤ)*u,(N:ℤ)*t;1,1],by
    rw [Matrix.det_fin_two_of]
    dsimp only [bezoutLeft,bezoutRight]
    linear_combination (bezout cop).property⟩
  have e : dilatePoint (r*N) hb (point cop z) = g • dilatePoint N hn z := by
    apply UpperHalfPlane.ext
    change ((r*N:ℕ):ℂ)*(point cop z:ℂ) = _
    rw [point_coe,coe_specialLinearGroup_apply]
    simp [g,dilatePoint]
    have nz : (r:ℂ) ≠ 0 := by exact_mod_cast (hp).ne_zero
    rw [show (N:ℂ)*((r:ℂ)*(z:ℂ))+r = r*((N:ℂ)*z+1) by ring,mul_div_assoc']
    rw [show (r:ℂ)*N *((u:ℂ)*(r*(z:ℂ))+t) = r*((r*u)*(N*z)+N*t) by ring,mul_div_mul_left _ _ nz]
  rw [e,analyticJ_invariant]

end OggCES.J0.AtkinLehner
