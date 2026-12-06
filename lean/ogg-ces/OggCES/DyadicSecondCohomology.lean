import OggCES.DyadicCocycleExtension
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! # Restriction in mathlib's second group cohomology

Normalize a representative by subtracting its value at (1,1). This
identifies primitives of the factor set with actual coboundaries,
also after restricting along a homomorphism. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open CategoryTheory groupCohomology

variable {G H A : Type} [Group G] [Group H] [CommGroup A]
abbrev trivialCoefficients (G A : Type) [Group G] [CommGroup A] := Rep.trivial ℤ G (Additive A)

def normalizedClass (c : cocycles₂ (trivialCoefficients G A)) : FactorSet G A where
  value g h := (c (g,h)-c (1,1)).toMul
  one_left g := by rw [cocycles₂_map_one_fst,sub_self]; rfl
  one_right g := by rw [cocycles₂_map_one_snd,Rep.trivial_ρ_apply,sub_self]; rfl
  cocycle g h k := by
    have hc := (mem_cocycles₂_iff _).mp c.property g h k
    change c (g*h,k)+c (g,h)=c (h,k)+c (g,h*k) at hc
    apply Additive.ofMul.injective
    change (c (g,h)-c (1,1))+(c (g*h,k)-c (1,1)) =
      (c (h,k)-c (1,1))+(c (g,h*k)-c (1,1))
    rw [show c (g,h)-c (1,1)+(c (g*h,k)-c (1,1)) = (c (g*h,k)+c (g,h))-(c (1,1)+c (1,1)) by abel,
      hc]
    abel

private theorem raw_boundary (v : H × H → Additive A) :
    v∈coboundaries₂ (trivialCoefficients H A) ↔
      ∃ b : H → Additive A, ∀ g h, b g+b h=b (g*h)+v (g,h) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,fun g h ↦ ?_⟩
    have eqn := congrFun hb (g,h)
    change b h-b (g*h)+b g=v (g,h) at eqn
    rw [← eqn]
    abel
  · rintro ⟨b,hb⟩
    refine ⟨b,funext fun ⟨g,h⟩ ↦ ?_⟩
    change b h-b (g*h)+b g=v (g,h)
    rw [show b h-b (g*h)+b g = b g+b h-b (g*h) by abel,hb]
    abel

theorem normalized_pull_boundary (c : cocycles₂ (trivialCoefficients G A)) (f : H →* G) :
    (fun z : H × H ↦ c (f z.1,f z.2))∈coboundaries₂ (trivialCoefficients H A) ↔
      ∃ t, ((normalizedClass c).pull f).IsPrimitive t := by
  rw [raw_boundary]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨fun g ↦ (b g-c (1,1)).toMul,fun g h ↦ ?_⟩
    apply Additive.ofMul.injective
    change b g-c (1,1)+(b h-c (1,1))=b (g*h)-c (1,1)+(c (f g,f h)-c (1,1))
    rw [show b g-c (1,1)+(b h-c (1,1))=b g+b h-(c (1,1)+c (1,1)) by abel,hb]
    abel
  · rintro ⟨t,ht⟩
    let b (g : H) := Additive.ofMul (t g)
    refine ⟨fun g ↦ b g+c (1,1),fun g h ↦ ?_⟩
    have eqn := congrArg Additive.ofMul (ht g h)
    change b g+b h=b (g*h)+(c (f g,f h)-c (1,1)) at eqn
    change b g+c (1,1)+(b h+c (1,1))=b (g*h)+c (1,1)+c (f g,f h)
    rw [show b g+c (1,1)+(b h+c (1,1))=b g+b h+(c (1,1)+c (1,1)) by abel,eqn]
    abel

/-- The actual restriction map of mathlib's cohomology functor. -/
abbrev secondRestriction (f : H →* G) (A : Type) [CommGroup A] :
    H2 (trivialCoefficients G A) ⟶ H2 (trivialCoefficients H A) :=
  groupCohomology.map f (𝟙 (trivialCoefficients H A)) 2

private theorem zero_of_primitive (c : cocycles₂ (trivialCoefficients G A))
    (h : ∃ t, (normalizedClass c).IsPrimitive t) : H2π _ c=0 :=
  (H2π_eq_zero_iff c).mpr ((normalized_pull_boundary c (MonoidHom.id G)).mpr h)

theorem secondRestriction_injective_of_primitives (f : H →* G)
    (detect : ∀ ω : FactorSet G A, (∃ t, (ω.pull f).IsPrimitive t) → ∃ t, ω.IsPrimitive t) :
    Function.Injective (secondRestriction f A) := by
  have kernel (x : H2 (trivialCoefficients G A)) (h : secondRestriction f A x=0) : x=0 := by
    induction x using H2_induction_on with
    | h c =>
      have eqn := H2π_comp_map_apply (A:=trivialCoefficients G A) f (𝟙 (trivialCoefficients H A)) c
      have z := (H2π_eq_zero_iff _).mp (eqn.symm.trans h)
      exact zero_of_primitive c (detect _ ((normalized_pull_boundary c f).mp z))
  intro x y eqn
  apply sub_eq_zero.mp
  apply kernel
  rw [map_sub,eqn,sub_self]

theorem secondCohomology_subsingleton_of_primitives
    (split : ∀ ω : FactorSet G A, ∃ t, ω.IsPrimitive t) :
    Subsingleton (H2 (trivialCoefficients G A)) := by
  have zero (x : H2 (trivialCoefficients G A)) : x=0 := by
    induction x using H2_induction_on with
    | h c => exact zero_of_primitive c (split _)
  exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩

end OggCES.J0.DyadicCohomology

