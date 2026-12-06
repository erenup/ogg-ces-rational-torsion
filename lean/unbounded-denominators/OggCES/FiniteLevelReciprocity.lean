module

public import OggCES.DescentCharacters
public import OggCES.FourierGalois
public import OggCES.CyclotomicAction

/-! Actual translation at a Fourier cusp and the determinant-square
matrix used in descent. Both identities apply at nonprime level. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.Reciprocity

open Matrix CongruenceSubgroup PowerSeries
open scoped MatrixGroups

variable {L : Type*} [Field L]

/-- The action q ↦ u q on power series, including its inverse. -/
def translateSeries (u : Lˣ) : PowerSeries L ≃+* PowerSeries L :=
  RingEquiv.ofRingHom (rescale u.val) (rescale (u⁻¹ : Lˣ).val)
    (by rw [← rescale_mul]; simp) (by rw [← rescale_mul]; simp)

/-- Translation of a meromorphic Fourier expansion. -/
def translate (u : Lˣ) : LaurentSeries L ≃+* LaurentSeries L :=
  IsFractionRing.ringEquivOfRingEquiv (translateSeries u)

private theorem act_series (s : L ≃+* L) (f : PowerSeries L) :
    FourierGalois.act L s (algebraMap (PowerSeries L) (LaurentSeries L) f) =
      algebraMap (PowerSeries L) (LaurentSeries L) (map s.toRingHom f) := by
  ext n
  change s ((f : LaurentSeries L).coeff n) = (((map s.toRingHom f) : LaurentSeries L).coeff n)
  simp only [PowerSeries.coeff_coe]
  split_ifs <;> simp

/-- Coefficient conjugation sends the actual translation by u to translation
by σ(u), for all meromorphic Laurent fractions. -/
theorem conjugates_translation (s : L ≃+* L) (u : Lˣ) (x : LaurentSeries L) :
    FourierGalois.act L s (translate u x) =
      translate (Units.map s.toMonoidHom u) (FourierGalois.act L s x) := by
  have onSeries (a : PowerSeries L) :
      FourierGalois.act L s (translate u (algebraMap _ _ a)) =
        translate (Units.map s.toMonoidHom u) (FourierGalois.act L s (algebraMap _ _ a)) := by
    simp only [translate,IsFractionRing.ringEquivOfRingEquiv_algebraMap,act_series]
    congr 1
    ext n
    simp [translateSeries, coeff_rescale]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries L) x
  simp only [map_div₀,onSeries]

/-- On the translation subgroup this is the cyclotomic exponent in the
reciprocity formula. -/
theorem cyclotomic_translation (s : L ≃+* L) (u : Lˣ) (d : ℕ)
    (cycl : s u.val = u.val ^ d) (x : LaurentSeries L) :
    FourierGalois.act L s (translate u x) = translate (u^d) (FourierGalois.act L s x) := by
  rw [conjugates_translation,show Units.map s.toMonoidHom u = u^d from Units.ext cycl]

variable {m : ℕ}
def torus (a : (ZMod m)ˣ) : SL(2,ZMod m) :=
  ⟨!![(a⁻¹ : (ZMod m)ˣ).val,0;0,a.val],by simp [Matrix.det_fin_two_of]⟩

def determinantDiagonal (a : (ZMod m)ˣ) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![1,0;0,a.val]

/-- The determinant-square matrix and its determinant-one representative
differ by a central scalar. -/
theorem determinant_square (a : (ZMod m)ˣ) :
    determinantDiagonal (a^2) = a.val • (torus a).val := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [determinantDiagonal,torus,pow_two]

/-- Lift the determinant-one representative at composite level, placing it
simultaneously in Γ₀(M) and Γ⁰(r) whenever M and r divide m. -/
theorem torus_lift (hm : m ≠ 0) (a : (ZMod m)ˣ) (M r : ℕ) (dM : M ∣ m) (dr : r ∣ m) :
    ∃ g : Gamma0 M, (g.val 0 1 : ZMod r) = 0 ∧
      g.val.val.map (Int.castRingHom (ZMod m)) = (torus a).val := by
  let s := m*m
  let : NeZero s := ⟨mul_ne_zero hm hm⟩
  have d : m ∣ s := dvd_mul_right _ _
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d a
  let A : ℤ := (v⁻¹ : (ZMod s)ˣ).val.val
  let D : ℤ := v.val.val
  have e : ((A*D-1 : ℤ) : ZMod s) = 0 := by simp [A,D]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have det : A*D - (m:ℤ)*(m*k) = 1 := by
    simp only [s,Nat.cast_mul] at hk
    linear_combination hk
  let g : SL(2,ℤ) := ⟨!![A,(m:ℤ);(m:ℤ)*k,D],by simpa [Matrix.det_fin_two_of] using det⟩
  have hmM : (m : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dM
  have hmr : (m : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dr
  have lower : g ∈ Gamma0 M := Gamma0_mem.mpr (by simp [g,hmM])
  refine ⟨⟨g,lower⟩,by simpa [g] using hmr,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g,torus,A,D]
  · exact congrArg Units.val ((map_inv (ZMod.unitsMap d) v).trans (congrArg Inv.inv hv))
  · exact congrArg Units.val hv

end OggCES.J0.Reciprocity
