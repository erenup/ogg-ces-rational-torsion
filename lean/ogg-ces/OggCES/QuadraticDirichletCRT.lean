import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Group.Units.Equiv

/-! # Factoring quadratic Dirichlet characters at coprime levels -/

namespace OggCES.J0.DyadicCharacter

/-- A quadratic character on the units modulo `a * b` is the product of
inflations of quadratic characters modulo the coprime factors `a` and `b`. -/
theorem quadratic_character_coprime {a b : ℕ} (cop : a.Coprime b)
    {G : Type*} [CommMonoid G] (χ : (ZMod (a * b))ˣ →* G) (square : ∀ t, χ t ^ 2 = 1) :
    ∃ (χa : (ZMod a)ˣ →* G) (χb : (ZMod b)ˣ →* G),
      (∀ t, χa t ^ 2 = 1) ∧ (∀ t, χb t ^ 2 = 1) ∧
      χ = χa.comp (ZMod.unitsMap (dvd_mul_right a b)) *
        χb.comp (ZMod.unitsMap (dvd_mul_left b a)) := by
  let d := ZMod.chineseRemainder cop
  let e := (Units.mapEquiv d.toMulEquiv).trans MulEquiv.prodUnits
  let θ := χ.comp e.symm.toMonoidHom
  let χa := θ.comp (MonoidHom.inl (ZMod a)ˣ (ZMod b)ˣ)
  let χb := θ.comp (MonoidHom.inr (ZMod a)ˣ (ZMod b)ˣ)
  have left (z : (ZMod (a * b))ˣ) : (e z).1 = ZMod.unitsMap (dvd_mul_right a b) z := by
    apply Units.ext
    exact DFunLike.congr_fun (RingHom.ext_zmod ((RingHom.fst _ _).comp d.toRingHom)
      (ZMod.castHom (dvd_mul_right a b) (ZMod a))) z.val
  have right (z : (ZMod (a * b))ˣ) : (e z).2 = ZMod.unitsMap (dvd_mul_left b a) z := by
    apply Units.ext
    exact DFunLike.congr_fun (RingHom.ext_zmod ((RingHom.snd _ _).comp d.toRingHom)
      (ZMod.castHom (dvd_mul_left b a) (ZMod b))) z.val
  refine ⟨χa, χb, fun t ↦ square _, fun t ↦ square _, ?_⟩
  apply MonoidHom.ext
  intro z
  change χ z = θ (ZMod.unitsMap (dvd_mul_right a b) z, 1) *
    θ (1, ZMod.unitsMap (dvd_mul_left b a) z)
  rw [← left, ← right, ← map_mul]
  have product : ((e z).1, (1 : (ZMod b)ˣ)) * (1, (e z).2) = e z :=
    Prod.ext (mul_one _) (one_mul _)
  rw [product]
  exact (congrArg χ (e.symm_apply_apply z)).symm

end OggCES.J0.DyadicCharacter

