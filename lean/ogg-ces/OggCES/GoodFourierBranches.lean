import OggCES.AtkinLehnerSquare
import OggCES.FourierRotationPole

/-! All r+1 Fourier embeddings above the forgetting map at a good prime. -/

section
noncomputable section

namespace OggCES.J0.GoodFourier

open Function HeckeBranches BadHecke Weierstrass

variable {p r N : ℕ} [Fact p.Prime] [Fact r.Prime] {E : Type*} [Field E]
  (ι : ℤ_[p] →+* E) (hi : Injective ι) (hn : 0 < N) (cop : r.Coprime N)

local notation "hp" => (Fact.out (p := r.Prime))
local notation "hb" => (level_pos r hn)
local notation "B" => GlobalTate.field ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))
local notation "A" => GlobalTate.field ℚ N hn.ne'
local notation "T" => FractionRing (PowerSeries E)

def forget : A →+* B := Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)
def dilate : A →+* B := Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))

theorem forget_series (x : A) : sourceMap hb (forget (r:=r) hn x) = sourceMap hn x := by
  obtain ⟨u,rfl⟩ := (Degeneracy.fourierEquiv hn.ne').surjective x
  let v : IntegralFourier.jField (r*N) := ⟨u.val,IntegralFourier.jField_mono (dvd_mul_left N r) u.property⟩
  change sourceMap hb (Degeneracy.fourierEquiv (hb).ne' v) = _
  rw [source_fourier,source_fourier]

theorem dilate_series (x : A) :
    sourceMap hb (dilate (r:=r) hn x) = IntegralFourier.substitute r (hp).ne_zero (sourceMap hn x) := by
  obtain ⟨u,rfl⟩ := (Degeneracy.fourierEquiv hn.ne').surjective x
  have e : dilate (r:=r) hn (Degeneracy.fourierEquiv hn.ne' u) =
        Degeneracy.fourierEquiv (hb).ne' (IntegralFourier.degeneracy (hp).ne_zero (dvd_refl (r*N)) u) :=
    Degeneracy.inclusion_function _ _ _ _ u
  rw [e,source_fourier,source_fourier]
  rfl

def base : A →+* T :=
  (rotation ι hi 1 one_ne_zero).comp ((IntegralFourier.substitute r (hp).ne_zero).comp (sourceMap hn))

def branch {ζ : E} (hz : IsPrimitiveRoot ζ r) : Option (Fin r) → B →+* T
  | none => base ι hi hb (r:=r)
  | some i => (seriesBranch ι hi hn hz i).comp (AtkinLehner.transform hn cop)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem restrict_good {ζ : E} (hz : IsPrimitiveRoot ζ r) (i : Option (Fin r)) :
    (branch ι hi hn cop hz i).comp (forget (r:=r) hn) = base ι hi hn (r:=r) := by
  cases i with
  | none =>
    apply RingHom.ext
    intro x
    simp only [branch,base,RingHom.comp_apply,forget_series]
  | some i =>
    apply RingHom.ext
    intro x
    have e : (AtkinLehner.transform hn cop) (forget (r:=r) hn x) = dilate (r:=r) hn x := RingHom.congr_fun (AtkinLehner.after_forget hn cop) x
    have k := RingHom.congr_fun (restrict_series ι hi hn hz i) x
    exact (congrArg (seriesBranch ι hi hn hz i) e).trans (k.trans
      (rotation_dilation ι hi 1 one_ne_zero (one_pow r) (sourceMap hn x)).symm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem after_dilate {ζ : E} (hz : IsPrimitiveRoot ζ r) (i : Fin r) (x : A) :
    branch ι hi hn cop hz (some i) (dilate (r:=r) hn x) =
      rotation ι hi (ζ^i.val) (pow_ne_zero _ (hz.isUnit (hp).ne_zero).ne_zero) (sourceMap hn x) := by
  have e : (AtkinLehner.transform hn cop) (dilate (r:=r) hn x) = forget (r:=r) hn x := RingHom.congr_fun (AtkinLehner.after_dilation hn cop) x
  exact (congrArg (seriesBranch ι hi hn hz i) e).trans
    (congrArg (rotation ι hi (ζ^i.val) (pow_ne_zero _ (hz.isUnit (hp).ne_zero).ne_zero)) (forget_series hn x))

theorem last_after_dilate {ζ : E} (hz : IsPrimitiveRoot ζ r) (x : A) :
    branch ι hi hn cop hz none (dilate (r:=r) hn x) =
      rotation ι hi 1 one_ne_zero (IntegralFourier.substitute (r*r) (mul_ne_zero (hp).ne_zero (hp).ne_zero) (sourceMap hn x)) := by
  simp only [branch,base,RingHom.comp_apply,dilate_series,IntegralFourier.substitute_mul]

theorem branch_injective {ζ : E} (hz : IsPrimitiveRoot ζ r) : Injective (branch ι hi hn cop hz) := by
  let j : IntegralFourier.jField N := ⟨IntegralFourier.j,by
    simpa only [IntegralFourier.substitute_one] using IntegralFourier.jField_generator (N:=N) one_ne_zero (one_dvd _)⟩
  let x := Degeneracy.fourierEquiv hn.ne' j
  have not_equal (i : Fin r) : branch ι hi hn cop hz (some i) ≠ branch ι hi hn cop hz none := by
    intro eq
    have e := RingHom.congr_fun eq (dilate (r:=r) hn x)
    rw [after_dilate,last_after_dilate,show sourceMap hn x = IntegralFourier.j from source_fourier hn j] at e
    exact rotation_j_ne_dilated ι hi _ (r*r) (by have h := (hp).one_lt; nlinarith) e
  rintro (_|i) (_|j) eq
  · rfl
  · exact False.elim (not_equal j eq.symm)
  · exact False.elim (not_equal i eq)
  · have h : seriesBranch ι hi hn hz i = seriesBranch ι hi hn hz j := by
      apply RingHom.ext
      intro b
      obtain ⟨y,rfl⟩ := (AtkinLehner.involution hn cop).surjective b
      exact RingHom.congr_fun eq y
    exact congrArg some (seriesBranch_injective ι hi hn hz h)

end OggCES.J0.GoodFourier
