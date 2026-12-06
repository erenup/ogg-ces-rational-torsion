import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # Normalized factor sets and their central extensions

The coefficient group has trivial action. A primitive is the
multiplicative coboundary that is needed in Step 2 of Lemma D2. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]

structure FactorSet (G A : Type*) [Group G] [CommGroup A] where
  value : G → G → A
  one_left : ∀ g, value 1 g = 1
  one_right : ∀ g, value g 1 = 1
  cocycle : ∀ g h k, value g h * value (g*h) k = value h k * value g (h*k)

namespace FactorSet
variable (ω : FactorSet G A)

def pull (f : H →* G) : FactorSet H A where
  value g h := ω.value (f g) (f h)
  one_left _ := by rw [map_one,ω.one_left]
  one_right _ := by rw [map_one,ω.one_right]
  cocycle g h k := by simpa only [map_mul] using ω.cocycle (f g) (f h) (f k)

def IsPrimitive (t : G → A) : Prop :=
  ∀ g h, t g * t h = t (g*h) * ω.value g h

theorem primitive_one {t : G → A} (ht : ω.IsPrimitive t) : t 1 = 1 := by
  simpa using (mul_left_cancel (show t 1 * t 1 = t 1 * 1 by simpa only [one_mul,ω.one_left] using ht 1 1))

@[ext] structure Extension (ω : FactorSet G A) where
  base : G
  coeff : A

instance : Group ω.Extension where
  mul x y := ⟨x.base*y.base,x.coeff*y.coeff*ω.value x.base y.base⟩
  one := ⟨1,1⟩
  inv x := ⟨x.base⁻¹,(x.coeff*ω.value x.base⁻¹ x.base)⁻¹⟩
  mul_assoc x y z := by
    ext
    · exact mul_assoc _ _ _
    · change _ * _ * _ * _ * ω.value (x.base*y.base) z.base =
        x.coeff*(y.coeff*z.coeff*ω.value y.base z.base)*ω.value x.base (y.base*z.base)
      rw [show x.coeff*y.coeff*ω.value x.base y.base*z.coeff*ω.value (x.base*y.base) z.base =
        (x.coeff*y.coeff*z.coeff)*(ω.value x.base y.base*ω.value (x.base*y.base) z.base) by ac_rfl,
        ω.cocycle]
      ac_rfl
  one_mul x := by
    apply Extension.ext (one_mul _)
    change 1*x.coeff*ω.value 1 x.base=x.coeff
    simp [ω.one_left]
  mul_one x := by
    apply Extension.ext (mul_one _)
    change x.coeff*1*ω.value x.base 1=x.coeff
    simp [ω.one_right]
  inv_mul_cancel x := by
    apply Extension.ext (inv_mul_cancel _)
    change (x.coeff*ω.value x.base⁻¹ x.base)⁻¹*x.coeff*ω.value x.base⁻¹ x.base=1
    rw [mul_assoc,inv_mul_cancel]

@[simp] theorem base_mul (x y : ω.Extension) : (x*y).base=x.base*y.base := rfl
@[simp] theorem coeff_mul (x y : ω.Extension) :
    (x*y).coeff=x.coeff*y.coeff*ω.value x.base y.base := rfl
@[simp] theorem base_one : (1 : ω.Extension).base=1 := rfl
@[simp] theorem coeff_one : (1 : ω.Extension).coeff=1 := rfl
@[simp] theorem base_inv (x : ω.Extension) : (x⁻¹).base=x.base⁻¹ := rfl

def projection : ω.Extension →* G where
  toFun := Extension.base
  map_one' := rfl
  map_mul' _ _ := rfl

def scalar : A →* ω.Extension where
  toFun a := ⟨1,a⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp [ω.one_left]

theorem scalar_commute (a : A) (x : ω.Extension) : Commute (ω.scalar a) x := by
  change Extension.mk (ω:=ω) (1*x.base) (a*x.coeff*ω.value 1 x.base) =
    ⟨x.base*1,x.coeff*a*ω.value x.base 1⟩
  simp [ω.one_left,ω.one_right,mul_comm]

theorem scalar_injective : Function.Injective ω.scalar := fun _ _ h ↦ congrArg Extension.coeff h

theorem scalar_of_base_one (x : ω.Extension) (h : x.base=1) : ω.scalar x.coeff=x := by
  exact Extension.ext h.symm rfl

/-- A primitive on a subgroup or a factor defines a homomorphic lift. -/
def liftAlong (f : H →* G) (t : H → A) (ht : (ω.pull f).IsPrimitive t) : H →* ω.Extension where
  toFun h := ⟨f h,(t h)⁻¹⟩
  map_one' := by ext <;> simp [primitive_one _ ht]
  map_mul' x y := by
    apply Extension.ext (map_mul _ _ _)
    have eqn := ht x y
    change t x * t y = t (x*y) * ω.value (f x) (f y) at eqn
    change (t (x*y))⁻¹ = (t x)⁻¹ * (t y)⁻¹ * ω.value (f x) (f y)
    rw [← mul_inv,eqn]
    simp [mul_comm]

/-- A splitting recovers a primitive by taking the inverse of its scalar coordinate. -/
theorem primitive_of_splitting (s : G →* ω.Extension) (hs : ∀ g, (s g).base=g) :
    ω.IsPrimitive (fun g ↦ (s g).coeff⁻¹) := by
  intro g h
  have eqn := congrArg Extension.coeff (map_mul s g h)
  change (s (g*h)).coeff = (s g).coeff*(s h).coeff*ω.value (s g).base (s h).base at eqn
  change (s g).coeff⁻¹ * (s h).coeff⁻¹ = (s (g*h)).coeff⁻¹ * _
  rw [eqn,hs,hs]
  simp [mul_comm]

/-- A primitive is equivalently a character extending the identity on the scalar group. -/
theorem primitive_iff_retraction :
    (∃ t, ω.IsPrimitive t) ↔ ∃ R : ω.Extension →* A, ∀ a, R (ω.scalar a) = a := by
  constructor
  · rintro ⟨t,ht⟩
    let R : ω.Extension →* A := {
      toFun := fun x ↦ x.coeff * t x.base
      map_one' := by change 1*t 1=1; rw [ω.primitive_one ht,one_mul]
      map_mul' := fun x y ↦ by
        change (x.coeff*y.coeff*ω.value x.base y.base)*t (x.base*y.base) = _
        rw [show x.coeff*y.coeff*ω.value x.base y.base*t (x.base*y.base) =
          x.coeff*y.coeff*(t (x.base*y.base)*ω.value x.base y.base) by ac_rfl,← ht]
        ac_rfl }
    exact ⟨R,fun a ↦ by change a*t 1=a; rw [ω.primitive_one ht,mul_one]⟩
  · rintro ⟨R,hR⟩
    let s (g : G) : ω.Extension := ⟨g,1⟩
    refine ⟨fun g ↦ R (s g),fun g h ↦ ?_⟩
    have m : s g*s h = s (g*h)*ω.scalar (ω.value g h) := by
      apply Extension.ext
      · change g*h=(g*h)*1; simp
      · change 1*1*ω.value g h=1*ω.value g h*ω.value (g*h) 1; simp [ω.one_right]
    rw [← map_mul,m,map_mul,hR]

end FactorSet
end OggCES.J0.DyadicCohomology

