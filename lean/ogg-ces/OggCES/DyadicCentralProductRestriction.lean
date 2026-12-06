import OggCES.DyadicCocycleExtension
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Restriction of factor sets on a central product

In Lemma C the two factors commute after lifting, because the first one
has no dyadic characters. The sign character on the second factor then
removes the diagonal involution. This gives a cochain proof of the
inflation and restriction steps. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
namespace FactorSet

variable {G H Q A : Type*} [Group G] [Group H] [Group Q] [CommGroup A]

private theorem lifts_unique (ω : FactorSet Q A) (f g : G →* ω.Extension)
    (same : ∀ x, (f x).base=(g x).base) (rigid : ∀ χ : G →* A, χ=1) : f=g := by
  let δ : G →* A := {
    toFun x := (f x).coeff / (g x).coeff
    map_one' := by simp
    map_mul' x y := by
      simp only [map_mul,coeff_mul,same]
      simp only [mul_div_mul_right_eq_div,mul_div_mul_comm] }
  ext x : 1
  apply Extension.ext (same x)
  exact div_eq_one.mp (DFunLike.congr_fun (rigid δ) x)

private theorem lifts_commute (ω : FactorSet Q A) (f : G →* ω.Extension) (g : H →* ω.Extension)
    (cross : ∀ x y, Commute (f x).base (g y).base) (rigid : ∀ χ : G →* A, χ=1) :
    ∀ x y, Commute (f x) (g y) := by
  intro x y
  let h := ((MulAut.conj (g y)).toMonoidHom).comp f
  have eqn : h=f := lifts_unique ω h f (fun z ↦ by
    change (g y*f z*(g y)⁻¹).base=_
    rw [base_mul,base_mul,base_inv,← (cross z y).eq,mul_inv_cancel_right]) rigid
  have ev : g y*f x*(g y)⁻¹=f x := DFunLike.congr_fun eqn x
  exact ((mul_inv_eq_iff_eq_mul.mp ev).symm : f x*g y=g y*f x)

private theorem split_quotient (ω : FactorSet Q A) {P : Type*} [Group P]
    (ρ : P →* Q) (onto : Function.Surjective ρ) (f : P →* ω.Extension)
    (base : ∀ x, (f x).base=ρ x) (kernel : ρ.ker ≤ f.ker) : ∃ t, ω.IsPrimitive t := by
  let s := ρ.liftOfRightInverse _ (Function.surjInv_eq onto) ⟨f,kernel⟩
  have hs : s.comp ρ=f := ρ.liftOfRightInverse_comp _ (Function.surjInv_eq onto) ⟨f,kernel⟩
  refine ⟨_,ω.primitive_of_splitting s ?_⟩
  intro q
  obtain ⟨x,rfl⟩ := onto q
  exact (congrArg Extension.base (DFunLike.congr_fun hs x)).trans (base x)

/-- Restriction to the second factor detects triviality provided the
restriction to the first factor splits, the first factor has no characters,
and the sign on the common involution extends to the second factor. -/
theorem central_product_primitive (ω : FactorSet Q A) (ρ : G × H →* Q)
    (onto : Function.Surjective ρ) (z : G × H) (two : z^2=1) (hz : ρ z=1)
    (ker : ∀ x, ρ x=1 → x=1 ∨ x=z)
    (rigid : ∀ χ : G →* A, χ=1) (ψ : H →* A)
    (sign : ∀ a : A, a^2=1 → a=1 ∨ a=ψ z.2)
    (left : ∃ t, (ω.pull (ρ.comp (MonoidHom.inl G H))).IsPrimitive t)
    (right : ∃ t, (ω.pull (ρ.comp (MonoidHom.inr G H))).IsPrimitive t) :
    ∃ t, ω.IsPrimitive t := by
  obtain ⟨u,hu⟩ := left
  obtain ⟨v,hv⟩ := right
  let l := ω.liftAlong _ u hu
  let r := ω.liftAlong _ v hv
  have comm := lifts_commute ω l r (fun x y ↦ (MonoidHom.commute_inl_inr x y).map ρ) rigid
  let f := l.noncommCoprod r comm
  have base (x : G × H) : (f x).base=ρ x := by
    change ρ (x.1,1)*ρ (1,x.2)=ρ x
    rw [← map_mul]
    simp
  let c := (f z).coeff
  have fc : ω.scalar c=f z := ω.scalar_of_base_one _ ((base z).trans hz)
  have sq : c^2=1 := ω.scalar_injective (by rw [map_pow,fc,← map_pow,two,map_one,map_one])
  rcases sign c sq with good | twist
  · apply split_quotient ω ρ onto f base
    intro x hx
    rcases ker x hx with hx' | hx'
    · subst x; exact f.map_one
    · subst x
      rw [MonoidHom.mem_ker,← fc,good,map_one]
  · let χ := (ω.scalar.comp ψ).comp (MonoidHom.snd G H)
    let F : G × H →* ω.Extension := {
      toFun := fun x ↦ f x*χ x
      map_one' := by simp
      map_mul' x y := by
        simp only [map_mul]
        have swap : Commute (χ x) (f y) := ω.scalar_commute _ _
        simp only [mul_assoc]
        rw [← mul_assoc (f y),← swap.eq,mul_assoc] }
    apply split_quotient ω ρ onto F (fun x ↦ by change (f x).base*1=ρ x; rw [mul_one,base])
    intro x hx
    rcases ker x hx with hx' | hx'
    · subst x; exact F.map_one
    · subst x
      change f z*ω.scalar (ψ z.2)=1
      rw [← twist,← fc,← map_mul,← pow_two,sq,map_one]

end FactorSet
end OggCES.J0.DyadicCohomology

