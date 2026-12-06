import OggCES.CubicTwoProjectiveRestriction
import OggCES.DyadicModularEigenDescent

/-! # Hilbert 90 for cube classes fixed by a Borel subgroup -/

noncomputable section
namespace OggCES.J0.CubicDescent
open DyadicCohomology groupCohomology
attribute [local instance] Units.mulDistribMulActionRight

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L]

private def cubeRatios (x : Lˣ) : Subgroup G where
  carrier := {g | ∃ y : Lˣ, y^3=g • x/x}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro g h ⟨v,hv⟩ ⟨w,hw⟩
    refine ⟨(g • w)*v,?_⟩
    rw [mul_pow,← smul_pow',hw,hv,smul_div',mul_smul]
    simp
  inv_mem' := by
    rintro g ⟨v,hv⟩
    refine ⟨(g⁻¹ • v)⁻¹,?_⟩
    rw [inv_pow,← smul_pow',hv,smul_div',inv_smul_smul,inv_div]

private theorem defect_law (b : G → Lˣ) (g h k : G) :
    rootDefect b g h * rootDefect b (g*h) k=(g • rootDefect b h k)*rootDefect b g (h*k) := by
  simp only [rootDefect,smul_div',smul_mul',mul_smul,mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

/-- An invariant cube class descends to the fixed field. If every cubic
character of B extends, the cube factor can be chosen in the B-fixed field. -/
theorem cube_fixed_factor [Finite G] [FaithfulSMul G L] (B : Subgroup G)
    (fixed : ∀ (g : G) (z : rootsOfUnity 3 L), g • z.val=z.val)
    (detect : ∀ ω : FactorSet G (rootsOfUnity 3 L),
      (∃ t, (ω.pull B.subtype).IsPrimitive t) → ∃ t, ω.IsPrimitive t)
    (extend : ∀ χ : B →* rootsOfUnity 3 L, ∃ ψ : G →* rootsOfUnity 3 L, ψ.comp B.subtype=χ)
    (x : Lˣ) (cubes : ∀ g : G, ∃ y : Lˣ, y^3=g • x/x) (inv : ∀ h : B, h.val • x=x) :
    ∃ v k : Lˣ, x=v*k^3 ∧ (∀ g : G, g • v=v) ∧ (∀ h : B, h.val • k=k) := by
  classical
  let b (g : G) := if g∈B then (1 : Lˣ) else (cubes g).choose
  have onB (g : B) : b g.val=1 := if_pos g.property
  have b1 : b 1=1 := onB 1
  have root (g : G) : b g^3=g • x/x := by
    by_cases h : g∈B
    · rw [show b g=1 from onB ⟨g,h⟩,one_pow,inv ⟨g,h⟩,div_self']
    · simpa only [b,if_neg h] using (cubes g).choose_spec
  let w (g h : G) : rootsOfUnity 3 L := ⟨rootDefect b g h,by
    change rootDefect b g h ^ 3 = 1
    simp only [rootDefect,div_pow,mul_pow,← smul_pow',root,smul_div',mul_smul]
    simp [div_eq_mul_inv,mul_assoc,mul_left_comm]⟩
  let ω : FactorSet G (rootsOfUnity 3 L) := {
    value := w
    one_left := fun g => Subtype.ext (by change rootDefect b 1 g=1; simp [rootDefect,b1])
    one_right := fun g => Subtype.ext (by change rootDefect b g 1=1; simp [rootDefect,b1])
    cocycle := fun g h k => Subtype.ext (by
      change rootDefect b g h * rootDefect b (g*h) k=rootDefect b h k * rootDefect b g (h*k)
      rw [defect_law,fixed g (w h k)]) }
  have trivialB (g h : B) : ω.value g.val h.val=1 := by
    apply Subtype.ext
    change b g.val*(g.val • b h.val)/b (g*h).val = 1
    rw [onB,onB,onB,smul_one,mul_one,div_one]
  obtain ⟨t,ht⟩ := detect ω ⟨fun _ => 1,fun g h => by
    change 1*1=1*ω.value g.val h.val
    rw [trivialB]⟩
  let χ : B →* rootsOfUnity 3 L := {
    toFun h := t h.val
    map_one' := ω.primitive_one ht
    map_mul' g h := by simpa only [Subgroup.coe_mul,trivialB,mul_one] using (ht g.val h.val).symm }
  obtain ⟨ψ,extχ⟩ := extend χ
  let s (g : G) := t g/ψ g
  have hs : ω.IsPrimitive s := by
    intro g h
    change t g/ψ g*(t h/ψ h)=t (g*h)/ψ (g*h)*ω.value g h
    rw [← mul_div_mul_comm,ht,map_mul]
    simp only [div_eq_mul_inv]
    ac_rfl
  have sb (g : B) : s g.val=1 := div_eq_one.mpr (DFunLike.congr_fun extχ g).symm
  let d (g : G) := b g/(s g).val
  have hd : IsMulCocycle₁ d := by
    intro g h
    have scale := congrArg Subtype.val (hs g h)
    change (s g).val*(s h).val=(s (g*h)).val*rootDefect b g h at scale
    have prod : b g*(g • b h)=b (g*h)*rootDefect b g h := by simp [rootDefect]
    change b (g*h)/(s (g*h)).val=g • (b h/(s h).val)*(b g/(s g).val)
    rw [smul_div',fixed,mul_comm (_ / _) (b g / _),← mul_div_mul_comm,prod,scale,mul_div_mul_right_eq_div]
  obtain ⟨k,hk⟩ := hilbert90_of_faithful_action d hd
  refine ⟨x/k^3,k,(div_mul_cancel ..).symm,fun g => div_eq_one.mp ?_,fun h => div_eq_one.mp ?_⟩
  · calc
      _ = (g • x/x)/(g • k/k)^3 := by rw [smul_div',smul_pow',div_pow,div_div_div_comm]
      _ = (b g/(b g/(s g).val))^3 := by rw [← root,hk]; exact (div_pow ..).symm
      _ = 1 := by rw [div_div_cancel]; exact (mem_rootsOfUnity 3 _).mp (s g).property
  · rw [hk]
    change b h.val/(s h.val).val=1
    rw [onB,sb,Subgroup.coe_one,div_one]

/-- In the congruence quotient a single translation ratio suffices to
descend a Borel-invariant function as a fixed factor times a cube. -/
theorem projective_cube_factor_away_three {r e M m : ℕ} [hp : Fact r.Prime] (away : r≠3)
    (he : 0 < e) (hm : 0 < m) (dvd : M ∣ m) (cop : r.Coprime m)
    {K : Type} [Field K] [MulSemiringAction (projectiveProduct r e M m) K]
    [FaithfulSMul (projectiveProduct r e M m) K]
    (fixed : ∀ (q : projectiveProduct r e M m) (z : rootsOfUnity 3 K), q • z.val=z.val)
    (extend : ∀ χ : borelProduct (r:=r) he M m →* rootsOfUnity 3 K,
      ∃ ψ : projectiveProduct r e M m →* rootsOfUnity 3 K, ψ.comp (borelProduct he M m).subtype=χ)
    (x : Kˣ) (translation : ∃ y : Kˣ, y^3=levelProjection r e M m (levelTranslation M) • x/x)
    (inv : ∀ h : borelProduct (r:=r) he M m, h.val • x=x) :
    ∃ v k : Kˣ, x=v*k^3 ∧ (∀ g : projectiveProduct r e M m, g • v=v) ∧
      (∀ h : borelProduct (r:=r) he M m, h.val • k=k) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (r^e) := ⟨(pow_pos hp.out.pos _).ne'⟩
  have full : cubeRatios (G:=projectiveProduct r e M m) x=⊤ := by
    apply projective_generation he dvd cop _ _ translation
    exact fun g hg => ⟨1,by rw [one_pow,inv ⟨g,hg⟩,div_self']⟩
  exact cube_fixed_factor _ fixed (prime_to_three_primitive_of_borel away he M m (card_rootsOfUnity K 3)
    (fun a : rootsOfUnity 3 K => Subtype.ext a.property)) extend x (fun g =>
    (show g∈cubeRatios (G:=projectiveProduct r e M m) x from full ▸ Subgroup.mem_top _)) inv

/-- The tame-prime form with r≥5. -/
theorem projective_cube_factor {r e M m : ℕ} [hp : Fact r.Prime] (large : 5≤r)
    (he : 0 < e) (hm : 0 < m) (dvd : M ∣ m) (cop : r.Coprime m)
    {K : Type} [Field K] [MulSemiringAction (projectiveProduct r e M m) K]
    [FaithfulSMul (projectiveProduct r e M m) K]
    (fixed : ∀ (q : projectiveProduct r e M m) (z : rootsOfUnity 3 K), q • z.val=z.val)
    (extend : ∀ χ : borelProduct (r:=r) he M m →* rootsOfUnity 3 K,
      ∃ ψ : projectiveProduct r e M m →* rootsOfUnity 3 K, ψ.comp (borelProduct he M m).subtype=χ)
    (x : Kˣ) (translation : ∃ y : Kˣ, y^3=levelProjection r e M m (levelTranslation M) • x/x)
    (inv : ∀ h : borelProduct (r:=r) he M m, h.val • x=x) :
    ∃ v k : Kˣ, x=v*k^3 ∧ (∀ g : projectiveProduct r e M m, g • v=v) ∧
      (∀ h : borelProduct (r:=r) he M m, h.val • k=k) :=
  projective_cube_factor_away_three (by omega) he hm dvd cop fixed extend x translation inv

end OggCES.J0.CubicDescent

