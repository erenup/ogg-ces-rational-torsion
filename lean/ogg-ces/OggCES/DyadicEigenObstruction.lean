import OggCES.DyadicCocycleExtension
import OggCES.DyadicCohomologyCoefficients

/-! # The obstruction for a square class in Lemma D2

Choose the square roots to be dyadic constants on the subgroup where
the given element is an eigenfunction. The resulting normalized
two-cocycle has square one and has an explicit primitive there. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
attribute [local instance] Units.mulDistribMulActionRight
variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L]

def rootDefect (b : G → Lˣ) (g h : G) := b g*(g • b h)/b (g*h)

private theorem defect_square {x : Lˣ} {b : G → Lˣ} (root : ∀ g, b g^2=g • x/x) (g h : G) :
    rootDefect b g h ^ 2=1 := by
  simp only [rootDefect,div_pow,mul_pow,← smul_pow',root,smul_div',mul_smul]
  simp [div_eq_mul_inv,mul_assoc,mul_left_comm]

private theorem defect_identity (b : G → Lˣ) (g h k : G) :
    rootDefect b g h * rootDefect b (g*h) k=(g • rootDefect b h k)*rootDefect b g (h*k) := by
  simp only [rootDefect,smul_div',smul_mul',mul_smul,mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

private theorem mu_contains_square_roots_of_one (i : Mu →* Lˣ) (sign : i muSign= -1)
    (u : Lˣ) (square : u^2=1) : ∃ t : Mu, i t=u := by
  have sq : (u:L)^2=1 := congrArg Units.val square
  rcases sq_eq_one_iff.mp sq with e|e
  · exact ⟨1,i.map_one.trans (Units.ext e.symm)⟩
  · exact ⟨muSign,sign.trans (Units.ext e.symm)⟩

/-- Step 2's factor set and its primitive on the subgroup, including
the choice at the identity. -/
theorem square_class_factor_set (B : Subgroup G) (i : Mu →* Lˣ) (inj : Function.Injective i)
    (sign : i muSign= -1) (fixed : ∀ (g : G) a, g • i a=i a) (x : Lˣ)
    (squares : ∀ g : G, ∃ y : Lˣ, y^2=g • x/x)
    (eigen : ∀ h : B, ∃ a : Mu, i a=h.val • x/x) :
    ∃ (b : G → Lˣ) (ω : FactorSet G Mu), (∀ g, b g^2=g • x/x) ∧
      (∀ g h, i (ω.value g h)=rootDefect b g h) ∧ (∀ g h, ω.value g h^2=1) ∧
      ∃ β, (ω.pull B.subtype).IsPrimitive β := by
  classical
  have chooseConst (h : B) : ∃ β : Mu, i (β^2)=h.val • x/x ∧ (h=1 → β=1) := by
    by_cases u : h=1
    · subst h; exact ⟨1,by simp,fun _ ↦ rfl⟩
    obtain ⟨a,ha⟩ := eigen h
    obtain ⟨β,hβ⟩ := mu_has_roots a 2 (by decide)
    exact ⟨β,hβ ▸ ha,fun e ↦ (u e).elim⟩
  choose β hβ one using chooseConst
  let b (g : G) := if h : g∈B then i (β ⟨g,h⟩) else (squares g).choose
  have onB (g : B) : b g.val=i (β g) := dif_pos g.property
  have b1 : b 1=1 := (onB 1).trans (by rw [one 1 rfl,map_one])
  have root (g : G) : b g^2 = g • x/x := by
    by_cases h : g∈B
    · rw [show b g=i (β ⟨g,h⟩) from onB ⟨_,h⟩,← map_pow,hβ]
    · simpa only [b,dif_neg h] using (squares g).choose_spec
  choose w hw using fun g h : G ↦ mu_contains_square_roots_of_one i sign _ (defect_square root g h)
  let ω : FactorSet G Mu := {
    value := w
    one_left := fun g ↦ inj (by rw [hw,map_one]; simp [rootDefect,b1])
    one_right := fun g ↦ inj (by rw [hw,map_one]; simp [rootDefect,b1])
    cocycle := fun g h k ↦ inj (by
      rw [map_mul,map_mul,hw,hw,hw,hw,defect_identity]
      rw [← hw,fixed]) }
  refine ⟨b,ω,root,hw,fun g h ↦ inj (by change i (w g h^2)=_; rw [map_pow,hw,defect_square root,map_one]),β,?_⟩
  intro g h
  apply inj
  change i (β g*β h)=i (β (g*h)*w g.val h.val)
  rw [map_mul,map_mul,hw,rootDefect,onB,onB,fixed,show g.val*h.val=(g*h).val from rfl,onB]
  simp

end OggCES.J0.DyadicCohomology

