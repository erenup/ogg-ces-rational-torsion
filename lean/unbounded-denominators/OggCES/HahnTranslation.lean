module

public import OggCES.CongruenceFourierTower
public import OggCES.FiniteLevelReciprocity

/-! Rotation of a rational-exponent Fourier expansion. On the monomial of
exponent a the translation by one has eigenvalue exp(2πia). Coefficient
automorphisms conjugate the whole character, at all denominators at once. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function PowerSeries HahnSeries

abbrev Character := Multiplicative ℚ →* ℂˣ

def twist (χ : Character) (x : PuiseuxAmbient) : PuiseuxAmbient where
  coeff a := (χ (Multiplicative.ofAdd a):ℂ) * x.coeff a
  isPWO_support' := x.isPWO_support.mono (by intro a ha hz; exact ha (by simp [hz]))

@[simp] theorem twist_coeff (χ : Character) (x : PuiseuxAmbient) (a : ℚ) :
    (twist χ x).coeff a = (χ (Multiplicative.ofAdd a):ℂ)*x.coeff a := rfl

theorem support_twist (χ : Character) (x : PuiseuxAmbient) : (twist χ x).support = x.support := by
  ext a
  simp only [HahnSeries.mem_support,twist_coeff,mul_ne_zero_iff]
  exact ⟨And.right,fun h ↦ ⟨(χ _).ne_zero,h⟩⟩

theorem twist_mul (χ : Character) (x y : PuiseuxAmbient) : twist χ (x*y) = twist χ x * twist χ y := by
  ext a
  rw [twist_coeff,HahnSeries.coeff_mul,HahnSeries.coeff_mul,Finset.mul_sum]
  have eqs : Finset.antidiagonal (twist χ x).isPWO_support (twist χ y).isPWO_support a =
      Finset.antidiagonal x.isPWO_support y.isPWO_support a := by
    ext v
    simp only [Finset.mem_antidiagonal,support_twist]
  rw [eqs]
  apply Finset.sum_congr rfl
  intro ij hij
  have eqn := (Finset.mem_antidiagonal.mp hij).2.2
  rw [← eqn,show Multiplicative.ofAdd (ij.1+ij.2) = Multiplicative.ofAdd ij.1 * Multiplicative.ofAdd ij.2 from rfl,
    map_mul,Units.val_mul,twist_coeff,twist_coeff]
  ring

def twistHom (χ : Character) : PuiseuxAmbient →+* PuiseuxAmbient where
  toFun := twist χ
  map_mul' := twist_mul χ
  map_add' x y := by ext; simp [mul_add]
  map_zero' := by ext; simp
  map_one' := by
    ext a
    by_cases h : a = 0
    · subst a; simp
    · simp [h]

def twistEquiv (χ : Character) : PuiseuxAmbient ≃+* PuiseuxAmbient :=
  RingEquiv.ofRingHom (twistHom χ) (twistHom χ⁻¹)
    (by ext x a; change (χ (Multiplicative.ofAdd a):ℂ) * ((χ⁻¹ (Multiplicative.ofAdd a):ℂ)*x.coeff a) = _; simp)
    (by ext x a; change (χ⁻¹ (Multiplicative.ofAdd a):ℂ) * ((χ (Multiplicative.ofAdd a):ℂ)*x.coeff a) = _; simp)

def translationCharacter : Character where
  toFun x := Units.mk0 (Complex.exp (2*Real.pi*Complex.I*((Multiplicative.toAdd x:ℚ):ℂ))) (Complex.exp_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' x y := by
    apply Units.ext
    change Complex.exp (_*((((Multiplicative.toAdd x)+(Multiplicative.toAdd y):ℚ):ℂ))) = _*_
    rw [Rat.cast_add,mul_add,Complex.exp_add]
    rfl

theorem char_at_width {w : ℕ} (n : ℕ) :
    (translationCharacter (Multiplicative.ofAdd ((n:ℚ)/w)):ℂ) = RationalTranslation.phase w ^ n := by
  change Complex.exp (2*Real.pi*Complex.I*((((n:ℚ)/w):ℚ):ℂ)) = _
  simp only [RationalTranslation.phase,Periodic.qParam,Complex.ofReal_one,Complex.ofReal_inv,
    Complex.ofReal_natCast,Rat.cast_div,Rat.cast_natCast,div_one,← Complex.exp_natCast_mul]
  congr 1
  ring

def coefficientEquiv (σ : ℂ ≃+* ℂ) : PuiseuxAmbient ≃+* PuiseuxAmbient where
  toFun x := x.map σ.toRingHom
  invFun x := x.map σ.symm.toRingHom
  left_inv x := by ext; apply σ.symm_apply_apply
  right_inv x := by ext; apply σ.apply_symm_apply
  map_mul' _ _ := HahnSeries.map_mul σ.toRingHom.toNonUnitalRingHom
  map_add' _ _ := HahnSeries.map_add σ.toRingHom.toAddMonoidHom

def conjugateCharacter (σ : ℂ ≃+* ℂ) (χ : Character) : Character :=
  (Units.map σ.toMonoidHom).comp χ

/-- For every rational exponent and every coefficient automorphism, including
all levels simultaneously. -/
theorem conjugate_twist (σ : ℂ ≃+* ℂ) (χ : Character) (x : PuiseuxAmbient) :
    coefficientEquiv σ (twistEquiv χ x) =
    twistEquiv (conjugateCharacter σ χ) (coefficientEquiv σ x) := by
  ext a
  exact map_mul σ _ _

end OggCES.J0.CongruenceFourier
