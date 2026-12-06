import OggCES.TowerDivideCoordinate

section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open Function PowerSeries UpperHalfPlane ModularForm
open scoped MatrixGroups

variable {r : ℕ} (hr : 0 < r)

/-- Multiplication of the upper half-plane coordinate by r, realized by
conjugating the genuine coordinate division with the two modular inversions. -/
def towerMultiply : tower →+* tower :=
  (modularSlash ModularGroup.S).toRingHom.comp ((towerDivide hr).comp (modularSlash ModularGroup.S).toRingHom)

def TowerGenerator.multiply (i : TowerGenerator) : TowerGenerator := ((i.slash ModularGroup.S).divide hr).slash ModularGroup.S

theorem TowerGenerator.multiply_function (i : TowerGenerator) :
    (i.multiply hr).f = i.f ∘ dilatePoint r hr := by
  funext z
  change (((i.f ∣[(0:ℤ)] ModularGroup.S) ∘ dividePoint hr) ∣[(0:ℤ)] ModularGroup.S) z = _
  simp only [SL_slash_apply, neg_zero,zpow_zero,mul_one,comp_apply]
  apply congrArg i.f
  apply UpperHalfPlane.ext
  change ((ModularGroup.S • dividePoint hr (ModularGroup.S • z):ℍ):ℂ) = (r:ℂ)*z
  rw [modular_S_smul]
  change (-(((ModularGroup.S • z : ℍ):ℂ)/(r:ℂ)))⁻¹ = _
  rw [modular_S_smul]
  simp [div_eq_mul_inv,mul_comm]

theorem towerMultiply_generator (i : TowerGenerator) : towerMultiply hr i.value = (i.multiply hr).value := by
  change modularSlash ModularGroup.S (towerDivide hr (modularSlash ModularGroup.S i.value)) = _
  rw [modularSlash_value,towerDivide_generator,modularSlash_value]
  rfl

@[simp] theorem towerMultiply_divide (x : tower) : towerMultiply hr (towerDivide hr x) = x := by
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective x
  rw [towerDivide_generator,towerMultiply_generator]
  apply TowerGenerator.value_eq_of_function_eq
  rw [TowerGenerator.multiply_function]
  funext z
  exact congrArg i.f (divide_dilatePoint hr z)

@[simp] theorem towerDivide_multiply (x : tower) : towerDivide hr (towerMultiply hr x) = x := by
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective x
  rw [towerMultiply_generator,towerDivide_generator]
  apply TowerGenerator.value_eq_of_function_eq
  change (i.multiply hr).f ∘ dividePoint hr = i.f
  rw [TowerGenerator.multiply_function]
  funext z
  exact congrArg i.f (dilate_dividePoint hr z)

def towerCoordinateEquiv : tower ≃+* tower :=
  RingEquiv.ofRingHom (towerMultiply hr) (towerDivide hr)
    (RingHom.ext (towerMultiply_divide hr)) (RingHom.ext (towerDivide_multiply hr))

theorem specialize_substitute_complex (a : IntegralFourier.K) :
    IntegralFourier.specialize ℂ (IntegralFourier.substitute r hr.ne' a) =
      changeWidth r hr (IntegralFourier.specialize ℂ a) := by
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) a
  simp only [map_div₀, IntegralFourier.substitute_series, IntegralFourier.specialize_series,
    change_series,map_expand]

theorem divide_degeneracy {M N : ℕ} (d : r*M ∣ N) (v : IntegralFourier.jField M) :
    towerDivide hr (rationalFixedEmbedding N (IntegralFourier.degeneracy hr.ne' d v)).val =
      (rationalFixedEmbedding M v).val := by
  apply Subtype.ext
  change divideHahn hr (embedAt one_pos (IntegralFourier.specialize ℂ (IntegralFourier.substitute r hr.ne' v.val))) =
    embedAt one_pos (IntegralFourier.specialize ℂ v.val)
  rw [divideHahn_embed,specialize_substitute_complex hr,embed_change]

theorem multiply_degeneracy {M N : ℕ} (d : r*M ∣ N) (v : IntegralFourier.jField M) :
    towerMultiply hr (rationalFixedEmbedding M v).val =
      (rationalFixedEmbedding N (IntegralFourier.degeneracy hr.ne' d v)).val := by
  rw [← divide_degeneracy hr d v,towerMultiply_divide]

theorem multiply_pull {N : ℕ} (d : r ∣ N) (v : IntegralFourier.Functions (N/r)) :
    towerMultiply hr (rationalFixedEmbedding (N/r) v.toMul.val).val =
      (rationalFixedEmbedding N (IntegralFourier.pull N r v).toMul.val).val := by
  unfold IntegralFourier.pull
  rw [dif_pos ⟨hr.ne',d⟩]
  exact multiply_degeneracy hr _ _

/-- Return a lower-coordinate factorization to the original Fourier
coordinate. Its lower-level factor becomes exactly the degeneracy pullback. -/
theorem pull_root_of_divided_factor {M n : ℕ} {a : IntegralFourier.jField (r*M)}
    (nz : a.val ≠ 0) {v : IntegralFourier.jField M} {y : tower}
    (eqn : towerDivide hr (rationalFixedEmbedding (r*M) a).val = (rationalFixedEmbedding M v).val * y^n) :
    (rationalFixedEmbedding (r*M) (a / IntegralFourier.degeneracy hr.ne' (dvd_refl (r*M)) v)).val =
      (towerMultiply hr y)^n := by
  have eq := congrArg (towerMultiply hr) eqn
  rw [towerMultiply_divide,map_mul,map_pow,multiply_degeneracy hr (dvd_refl (r*M))] at eq
  let A := (rationalFixedEmbedding (r*M) a).val
  let V := (rationalFixedEmbedding (r*M) (IntegralFourier.degeneracy hr.ne' (dvd_refl (r*M)) v)).val
  have az : A ≠ 0 := by
    intro z
    have h : rationalFixedEmbedding (r*M) a=0 := Subtype.ext z
    exact nz (congrArg Subtype.val ((_root_.map_eq_zero _).mp h))
  have vz : V ≠ 0 := by
    intro z
    apply az
    change A = V * _ at eq
    rw [eq,z,zero_mul]
  rw [map_div₀]
  change A / V = _
  exact (div_eq_iff vz).mpr (eq.trans (mul_comm _ _))

end OggCES.J0.CongruenceFourier
