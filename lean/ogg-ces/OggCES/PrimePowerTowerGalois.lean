import OggCES.OrbitSquareReciprocity
import Mathlib.Data.Nat.Factorization.Basic

/-! Full coefficientwise Galois action on each prime-power principal layer.
At the doubled exponent every central involution reduces to a global sign
at the original exponent, including at the prime two. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Matrix CongruenceSubgroup UpperHalfPlane ModularForm
open scoped MatrixGroups
attribute [local instance] Gamma_normal

private theorem primePower_dvd_pair {p k A B : ℕ} (hp : p.Prime)
    (h : p^(k+k) ∣ A*B) : p^k ∣ A ∨ p^k ∣ B := by
  rcases eq_or_ne A 0 with rfl | ha
  · simp
  rcases eq_or_ne B 0 with rfl | hb
  · simp
  simp only [hp.pow_dvd_iff_le_factorization (mul_ne_zero ha hb),Nat.factorization_mul ha hb,
    Finsupp.coe_add,Pi.add_apply] at h
  rw [hp.pow_dvd_iff_le_factorization ha,hp.pow_dvd_iff_le_factorization hb]
  omega

/-- A square root of one at modulus p^(2k) reduces to an actual sign at
modulus p^k, with no oddness restriction. -/
theorem local_square_root_sign {p k : ℕ} (hp : p.Prime) (a : ℤ)
    (h : (a : ZMod (p^(k+k)))^2=1) : (a : ZMod (p^k)) = 1 ∨ (a : ZMod (p^k)) = -1 := by
  have z : (((a-1)*(a+1) : ℤ) : ZMod (p^(k+k))) = 0 := by
    push_cast
    linear_combination h
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  have ab := Int.natAbs_dvd_natAbs.mpr dv
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at ab
  rcases primePower_dvd_pair hp ab with l|r
  · left
    have d : ((p^k : ℕ) : ℤ) ∣ a-1 := Int.natAbs_dvd_natAbs.mp l
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at eq
    exact sub_eq_zero.mp eq
  · right
    have d : ((p^k : ℕ) : ℤ) ∣ a+1 := Int.natAbs_dvd_natAbs.mp r
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at eq
    exact eq_neg_of_add_eq_zero_left eq

theorem modularSlash_negative_identity (x : tower) : modularSlash (-1) x = x := by
  have h : (modularSlash (-1)).toRingHom = RingHom.id tower := by
    apply RingHom.eq_of_eqOn_of_field_closure_eq_top TowerGenerator.generate
    rintro _ ⟨v,rfl⟩
    change modularSlash (-1) v.value = v.value
    rw [modularSlash_value]
    apply TowerGenerator.value_eq_of_function_eq
    ext z
    simp [TowerGenerator.slash_f,SL_slash_apply]
  exact RingHom.congr_fun h x

abbrev primeLevel {p : ℕ} (hp : p.Prime) (k : ℕ) : ℕ+ := ⟨p^k,pow_pos hp.pos _⟩

/-- A full principal layer at a single prime is already inside the
j-orbit tower, even when its modulus is divisible by eight. -/
theorem primePower_fixed_mem_orbit {p : ℕ} (hp : p.Prime) (k : ℕ) {x : tower}
    (hx : x ∈ principalFixed (primeLevel hp k)) : x.val ∈ orbitTower := by
  let m := primeLevel hp k
  let M := primeLevel hp (k+k)
  have d : (m:ℕ) ∣ (M:ℕ) := ⟨p^k,pow_add p k k⟩
  apply (mem_orbit_iff_core x).mpr
  refine ⟨M,fun g hg ↦ ?_⟩
  obtain ⟨b,c,e⟩ := gammaZeroCore_entries hg
  have det := congrArg (Int.cast (R := ZMod M)) ((Matrix.det_fin_two g.val).symm.trans g.property)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_one] at det
  rw [b,zero_mul,sub_zero,← e] at det
  have square : (g 0 0 : ZMod (p^(k+k)))^2=1 := by
    rw [pow_two]; exact det
  obtain ⟨b',c',e'⟩ := gammaZeroCore_entries (gammaZeroCore_antitone d hg)
  rcases local_square_root_sign hp (g 0 0) square with plus | minus
  · have inG : g ∈ Gamma m := Gamma_mem.mpr ⟨plus,b',c',e'.symm.trans plus⟩
    exact hx g inG
  · have mat : reduceSL m g = reduceSL m (-1) := by
      ext i j
      change (g i j : ZMod m) = ((-1 : SL(2,ℤ)) i j : ZMod m)
      fin_cases i <;> fin_cases j
      · simp; exact minus
      · simpa using b'
      · simpa using c'
      · simp; exact e'.symm.trans minus
    exact (modularSlash_eq_of_coset hx ((matrix_class_iff m g (-1)).mpr mat)).trans (modularSlash_negative_identity x)

private def subfieldRestriction {F : Type*} [Field F] {S T : Subfield F} (U : Subfield T)
    (inside : ∀ x : U, x.val.val ∈ S) : U →+* S :=
  (T.subtype.comp U.subtype).codRestrict S.toSubring inside

private theorem subfieldRestriction_inclusion {F : Type*} [Field F] {S T : Subfield F}
    (le : S ≤ T) (U : Subfield T) (inside : ∀ x : U, x.val.val ∈ S) (x : U) :
    Subfield.inclusion le (subfieldRestriction U inside x) = x.val := Subtype.ext rfl

def fixedToOrbit {m : ℕ+} (inside : ∀ x : principalFixed m, x.val.val ∈ orbitTower) :
    principalFixed m →+* orbitTower :=
  subfieldRestriction (S := orbitTower) (T := tower) (principalFixed m) inside

private theorem fixedToOrbit_inclusion {m : ℕ+}
    (inside : ∀ x : principalFixed m, x.val.val ∈ orbitTower) (x : principalFixed m) :
    Subfield.inclusion orbitTower_le (fixedToOrbit inside x) = x.val :=
  subfieldRestriction_inclusion (S := orbitTower) (T := tower) orbitTower_le (principalFixed m) inside x

private theorem fixedGalois_mem {m : ℕ+}
    (inside : ∀ x : principalFixed m, x.val.val ∈ orbitTower)
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : principalFixed m) :
    Subfield.inclusion orbitTower_le (orbitGalois σ (fixedToOrbit inside x)) ∈
      principalFixed m := by
  apply orbitGalois_mem_principalFixed (y := fixedToOrbit inside x) σ
  rw [fixedToOrbit_inclusion]
  exact x.property

def fixedGaloisHom {m : ℕ+} (inside : ∀ x : principalFixed m, x.val.val ∈ orbitTower)
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) : principalFixed m →+* principalFixed m :=
  let f := (Subfield.inclusion orbitTower_le).comp
    ((orbitGalois σ).toRingHom.comp (fixedToOrbit inside))
  f.codRestrict (principalFixed m) (fixedGalois_mem inside σ)

/-- Coefficient Galois action on a whole principal layer known to embed
in the j-orbit field. Its subgroup is preserved; no auxiliary lift is chosen. -/
def fixedGaloisAction {m : ℕ+} (inside : ∀ x : principalFixed m, x.val.val ∈ orbitTower) :
    (algebraicConstants ≃ₐ[ℚ] algebraicConstants) →* (principalFixed m ≃+* principalFixed m) := by
  let f := fixedGaloisHom inside
  let j := fixedToOrbit inside
  have map (σ) (x : principalFixed m) : j (f σ x) = orbitGaloisAction σ (j x) := rfl
  have one (x : principalFixed m) : f 1 x=x := j.injective (by rw [map,map_one]; rfl)
  have mul (σ τ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : principalFixed m) : f (σ*τ) x = f σ (f τ x) :=
    j.injective (by rw [map,map,map,map_mul]; rfl)
  let e (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) : principalFixed m ≃+* principalFixed m :=
    RingEquiv.ofRingHom (f σ) (f σ⁻¹)
      (RingHom.ext fun x ↦ (mul σ σ⁻¹ x).symm.trans (by rw [mul_inv_cancel,one]; rfl))
      (RingHom.ext fun x ↦ (mul σ⁻¹ σ x).symm.trans (by rw [inv_mul_cancel,one]; rfl))
  exact {toFun := e, map_one' := RingEquiv.ext one, map_mul' := fun σ τ ↦ RingEquiv.ext (mul σ τ)}

/-- Actual Galois action on every prime-power layer. -/
def primePowerGalois {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (algebraicConstants ≃ₐ[ℚ] algebraicConstants) →* (principalFixed (primeLevel hp k) ≃+* principalFixed (primeLevel hp k)) :=
  fixedGaloisAction fun x ↦ primePower_fixed_mem_orbit hp k x.property

theorem primePowerGalois_coeff {p : ℕ} (hp : p.Prime) (k : ℕ)
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : principalFixed (primeLevel hp k)) (i : ℚ) :
    ((primePowerGalois hp k σ x).val.val.coeff i) =
      (complexLift σ) (x.val.val.coeff i) := rfl

end OggCES.J0.CongruenceFourier
