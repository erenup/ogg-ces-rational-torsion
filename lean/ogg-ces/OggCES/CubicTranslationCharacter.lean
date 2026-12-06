import OggCES.CubicDescentSubgroup
import OggCES.CubicRootMultiplier
import OggCES.ParabolicPowerClass

/-! # The class c_T of the translated cubic radical in the full tower -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter CongruenceSubgroup ModularGroup ReflectedFourier IntegralFourier
open scoped MatrixGroups

local notation "A" => modularGroupAction
local notation "C" => towerConjugation

theorem fixed_iff_action {H : Subgroup SL(2,ℤ)} (x : tower) :
    x ∈ slashFixed H ↔ ∀ g : H, A g.val x = x := by
  constructor
  · exact fun fixed g ↦ fixed g.val⁻¹ (H.inv_mem g.property)
  · intro fixed g hg
    simpa only [modularGroupAction,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using
      fixed (⟨g⁻¹,H.inv_mem hg⟩ : H)

theorem translated_action {M : ℕ} (three : 3 ∣ M) (g : Gamma0 M) (k : descentSubgroup M 3) (z : tower) :
    A k.val (A g.val z) = A g.val (A (conjugate three g⁻¹ k).val z) := by
  rw [← act_mul,← act_mul]
  change A (k.val*g.val) z = A (g.val*(g.val⁻¹*k.val*g.val⁻¹⁻¹)) z
  simp [mul_assoc]

theorem multiplier_translate {M : ℕ} (three : 3 ∣ M) (g : Gamma0 M)
    {y : tower} {χ : descentSubgroup M 3 →* MuThree}
    (law : Multiplier _ y χ) : Multiplier _ (A g.val y) (χ.comp (conjugate three g⁻¹)) := by
  intro k
  rw [translated_action three g k,law,map_mul,act_scalar,MonoidHom.comp_apply]

theorem multiplier_reflect {M : ℕ} {y : tower} {χ : descentSubgroup M 3 →* MuThree}
    (law : Multiplier _ y χ) : Multiplier _ (C y) ((χ.comp (reflect M))⁻¹) := by
  intro k
  rw [act_reflect,show conjugateMatrix k.val=(reflect M k).val from rfl,law,map_mul,conjugate_towerScalar]
  rfl

theorem multiplier_inv {H : Subgroup SL(2,ℤ)} {y : tower} {χ : H →* MuThree}
    (law : Multiplier H y χ) : Multiplier H y⁻¹ χ⁻¹ := by
  intro g
  rw [map_inv₀,law,mul_inv,MonoidHom.inv_apply,map_inv]

/-- The class is specified by any root of the translated quotient, using
the integral translation through the geometric left action. -/
def IsTranslationCharacter (M : ℕ) (x : tower) (χ : descentSubgroup M 3 →* MuThree) : Prop :=
  ∃ y : tower, y^3 = A T x / x ∧ Multiplier _ y χ

theorem root_ne {x y : tower} (nx : x ≠ 0) (root : y^3=A T x/x) : y ≠ 0 := by
  intro z
  exact (div_ne_zero ((map_ne_zero _).mpr nx) nx) (root.symm.trans (by rw [z,zero_pow (by decide : 3≠0)]))

theorem existsUnique_character {M : ℕ} (three : 3 ∣ M) (x : tower) (nx : x ≠ 0)
    (fixed : x ∈ slashFixed (descentSubgroup M 3)) (root : ∃ y : tower, y^3 = A T x/x) :
    ∃! χ, IsTranslationCharacter M x χ := by
  obtain ⟨y,hy⟩ := root
  have fx := (fixed_iff_action x).mp fixed
  have fix (g : descentSubgroup M 3) : A g.val (y^3) = y^3 := by
    rw [hy,map_div₀,show T=(translation M).val from rfl,translated_action three (translation M) g,fx,fx]
  obtain ⟨χ,hχ⟩ := multiplier_exists y (root_ne nx hy) fix
  refine ⟨χ,⟨y,hy,hχ⟩,?_⟩
  rintro ψ ⟨z,hz,hψ⟩
  exact multiplier_unique (root_ne nx hz) hψ (multiplier_congr_cube (root_ne nx hy) (hz.trans hy.symm) hχ)

/-- Complex conjugation relates c_T to the inverse translate, as in
Lemma cT(a). The proof compares two roots of the same tower element. -/
theorem character_reflection {M : ℕ} (three : 3 ∣ M) {x : tower} (nx : x ≠ 0) (cx : C x=x)
    {χ : descentSubgroup M 3 →* MuThree} (data : IsTranslationCharacter M x χ) :
    ∀ k, χ (reflect M k) = χ (conjugate three (translation M) k) := by
  obtain ⟨y,hy,law⟩ := data
  have ny := root_ne nx hy
  have ct : C (A T x) = A T⁻¹ x := by
    have eqn := act_reflect T⁻¹ x
    rw [map_inv conjugateMatrix T,reflected_translation,inv_inv,cx] at eqn
    exact eqn.symm
  have back : A T⁻¹ (A T x) = x := by rw [← act_mul,inv_mul_cancel,map_one]; rfl
  have pow : (C y)^3 = ((A T⁻¹ y)⁻¹)^3 := by
    rw [← map_pow,inv_pow,← map_pow,hy,map_div₀,map_div₀,ct,cx,back,inv_div]
  have nt : (A T⁻¹ y)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero _).mpr ny)
  have law' : Multiplier _ (A T⁻¹ y) (χ.comp (conjugate three (translation M))) := by
    simpa only [Subgroup.coe_inv,show (translation M).val=T from rfl,inv_inv] using multiplier_translate three (translation M)⁻¹ law
  have eqn := multiplier_unique ((map_ne_zero C).mpr ny) (multiplier_reflect law)
    (multiplier_congr_cube nt pow (multiplier_inv law'))
  intro k
  exact inv_inj.mp (DFunLike.congr_fun eqn k)

/-- If x itself is a cube and its root has character ψ, then the
character of the quotient is T.ψ / ψ, including the case ψ=1. -/
theorem character_of_cube {M : ℕ} (three : 3 ∣ M) {v : tower} {ψ : descentSubgroup M 3 →* MuThree}
    (law : Multiplier _ v ψ) : IsTranslationCharacter M (v^3)
      ((ψ.comp (conjugate three (translation M)⁻¹))/ψ) := by
  refine ⟨A T v/v,by rw [div_pow,map_pow],?_⟩
  exact multiplier_div (multiplier_translate three (translation M) law) law

theorem character_product {M : ℕ} {x z : tower} {χ ψ : descentSubgroup M 3 →* MuThree}
    (hx : IsTranslationCharacter M x χ) (hz : IsTranslationCharacter M z ψ) :
    IsTranslationCharacter M (x*z) (χ*ψ) := by
  obtain ⟨y,hy,ly⟩ := hx
  obtain ⟨w,hw,lw⟩ := hz
  refine ⟨y*w,?_,multiplier_mul ly lw⟩
  rw [mul_pow,hy,hw,map_mul,mul_div_mul_comm]

/-- The actual supported rational modular function defines c_T without a
CDT assumption. It has finite congruence period and satisfies reflection. -/
theorem rational_translation_character {M : ℕ} (mp : 0<M) (three : 3 ∣ M) (f : Functions (3*M))
    (allowed : LargePrime.Allowed (FourierDivisor.openDivisor (Nat.mul_pos (by decide : 0<3) mp).ne') 3 f)
    (supp : ∀ n>0, ¬3 ∣ n → PadicDisc.rationalFourierPattern 3 (3*M) f n = 0) :
    let x := (ParabolicNorm.dividedUnit (by decide : 0<3) f).val
    ∃! χ, IsTranslationCharacter M x χ ∧
      (∃ m : ℕ+, ∀ k : descentSubgroup M 3, k.val ∈ Gamma m → χ k=1) ∧
      ∀ k, χ (reflect M k) = χ (conjugate three (translation M) k) := by
  let u := ParabolicNorm.dividedUnit (by decide : 0<3) f
  have nf : f.toMul.val.val ≠ 0 := fun e ↦ f.toMul.ne_zero (Subtype.ext e)
  obtain ⟨fix,_,root⟩ := supported_parabolic_data CDT.WeakFields.integerCDT mp (by decide : 0<3)
    f.toMul.val nf ((FourierDivisor.openDivisor_multiple_iff _ f 3).mp allowed) supp
  obtain ⟨χ,data,unique⟩ := existsUnique_character three u.val u.ne_zero fix root
  have cx : C u.val = u.val := by
    apply Subtype.ext
    change coefficientEquiv complexConjugation (divideHahn (by decide : 0<3) _) = _
    rw [divideHahn_galois]
    exact congrArg (divideHahn (by decide : 0<3)) (congrArg Subtype.val (conjugate_rational (3*M) f.toMul.val))
  obtain ⟨y,hy,ly⟩ := data
  exact ⟨χ,⟨⟨y,hy,ly⟩,multiplier_period (root_ne u.ne_zero hy) ly,
    character_reflection three u.ne_zero cx ⟨y,hy,ly⟩⟩,fun ψ h ↦ unique ψ h.1⟩

end OggCES.J0.CubicDescent
