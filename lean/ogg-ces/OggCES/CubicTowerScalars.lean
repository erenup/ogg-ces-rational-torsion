import OggCES.CubicKernelBasis
import OggCES.OrbitRootNormalization
import OggCES.TowerModularCompatibility

/-! # Cubic constants in the full congruence Fourier tower

Every tower element with cube one comes from a unique complex cubic
root of unity. Geometric slash fixes that scalar, and coefficient
conjugation inverts it. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open CongruenceFourier RationalTranslation
open scoped MatrixGroups

private theorem root_power (u : MuThree) : (u.val : ℂ)^3 = 1 :=
  congrArg (fun t : ℂˣ ↦ (t:ℂ)) u.property

private theorem algebraic_root (u : MuThree) : (u.val : ℂ) ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨i,_,e⟩ := (phase_primitive (r:=3) (by decide)).eq_pow_of_pow_eq_one (root_power u)
  rw [← e]
  exact (algebraicClosure ℚ ℂ).pow_mem (algebraicPhase 3).property i

/-- The constant analytic generator associated to a complex cube root of unity. -/
def scalarGenerator (u : MuThree) : TowerGenerator := constantGenerator ⟨_,algebraic_root u⟩

@[simp] theorem scalarGenerator_function (u : MuThree) (z : UpperHalfPlane) :
    (scalarGenerator u).f z = (u.val : ℂ) := rfl

/-- The constant Fourier expansion of a complex cube root of unity. -/
def towerScalar : MuThree →* tower where
  toFun u := (scalarGenerator u).value
  map_one' := Subtype.ext ((constantGenerator_val _).trans (map_one HahnSeries.C))
  map_mul' u v := by
    apply Subtype.ext
    change (constantGenerator _).value.val = (constantGenerator _).value.val * (constantGenerator _).value.val
    rw [constantGenerator_val, constantGenerator_val, constantGenerator_val]
    exact map_mul HahnSeries.C (u.val : ℂ) (v.val : ℂ)

theorem towerScalar_val (u : MuThree) : (towerScalar u).val = HahnSeries.C (u.val : ℂ) :=
  constantGenerator_val _

theorem towerScalar_injective : Function.Injective towerScalar := by
  intro u v eqn
  have h := congrArg Subtype.val eqn
  rw [towerScalar_val, towerScalar_val] at h
  exact Subtype.ext (Units.ext (HahnSeries.C_injective h))

theorem towerScalar_ne_zero (u : MuThree) : towerScalar u ≠ 0 := by
  intro eqn
  have e := congrArg Subtype.val eqn
  rw [towerScalar_val] at e
  exact u.val.ne_zero (HahnSeries.C_injective (e.trans (map_zero HahnSeries.C).symm))

theorem slash_towerScalar (g : SL(2,ℤ)) (u : MuThree) : modularSlash g (towerScalar u) = towerScalar u :=
  constant_mem_levelOne ⟨_,algebraic_root u⟩ g trivial

theorem conjugate_towerScalar (u : MuThree) : towerConjugation (towerScalar u) = towerScalar u⁻¹ := by
  apply Subtype.ext
  change coefficientEquiv complexConjugation (towerScalar u).val = (towerScalar u⁻¹).val
  rw [towerScalar_val,towerScalar_val]
  have eqn : coefficientEquiv complexConjugation (HahnSeries.C (u.val:ℂ)) =
      HahnSeries.C (complexConjugation (u.val:ℂ)) :=
    HahnSeries.map_single (Γ:=ℚ) (a:=0) (r:=(u.val:ℂ)) complexConjugation.toRingHom.toZeroHom
  rw [eqn]
  apply congrArg HahnSeries.C
  change (starRingEnd ℂ) (u.val:ℂ) = (u.val⁻¹ : ℂˣ)
  rw [Units.val_inv_eq_inv_val]
  exact (RCLike.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (root_power u) (by decide))).symm

/-- An arbitrary cubic root of one in the field has a unique constant
scalar representative. -/
theorem existsUnique_towerScalar {y : tower} (power : y^3 = 1) :
    ∃! u : MuThree, towerScalar u = y := by
  let ω := (phase_primitive (r:=3) (by decide)).toRootsOfUnity
  have p : IsPrimitiveRoot (towerScalar ω) 3 := by
    refine IsPrimitiveRoot.of_map_of_injective (f:=tower.subtype) ?_ Subtype.val_injective
    change IsPrimitiveRoot (towerScalar ω).val 3
    rw [towerScalar_val, show (ω.val:ℂ) = phase 3 from IsPrimitiveRoot.val_toRootsOfUnity_coe _]
    exact (phase_primitive (r:=3) (by decide)).map_of_injective
      (f:=(HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective
  obtain ⟨i,_,e⟩ := p.eq_pow_of_pow_eq_one power
  have scalar : towerScalar (ω^i) = y := (map_pow towerScalar ω i).trans e
  exact ⟨ω^i,scalar,fun _ eqn ↦ towerScalar_injective (eqn.trans scalar.symm)⟩

theorem conjugate_rational (N : ℕ) (z : IntegralFourier.jField N) :
    towerConjugation (rationalFixedEmbedding N z).val = (rationalFixedEmbedding N z).val := by
  apply Subtype.ext
  change coefficientEquiv complexConjugation ((rationalFixedEmbedding N z).val).val =
    ((rationalFixedEmbedding N z).val).val
  rw [rationalFixedEmbedding_val, laurentAt_galois, ← FourierBaseChange.coefficients_asLaurent ℂ,
    FourierGalois.act_rational]

end OggCES.J0.CubicCharacter
