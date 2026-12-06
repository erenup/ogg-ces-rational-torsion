import OggCES.CubicBorelSchurDescent
import OggCES.DyadicLocalShears
import Theorems.Thm_Ihara_card_ker_dvd_two_of_stemExtension_SL2_ZMod_two_pow

/-! # Cubic central extensions of SL₂ at the prime two -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix DyadicCohomology
open scoped MatrixGroups

private def shearHom {R : Type*} [CommRing R] (upper : Bool) : Multiplicative R →* SL(2,R) where
  toFun t := if upper then upperShear t.toAdd else lowerShear t.toAdd
  map_one' := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    cases upper <;> fin_cases i <;> fin_cases j <;> simp [upperShear,lowerShear]
  map_mul' x y := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have entry (a b : SL(2,R)) : (a*b) i j=a i 0*b 0 j+a i 1*b 1 j := by
      change (a.val*b.val) i j=_
      rw [Matrix.mul_apply,Fin.sum_univ_two]
    rw [entry]
    cases upper <;> fin_cases i <;> fin_cases j <;> simp [upperShear,lowerShear,add_comm]

/-- The abelianization of SL₂(ℤ/p^e) is killed by p^e, via the two
families of elementary matrices. -/
theorem local_abelian_exponent {p e : ℕ} [Fact p.Prime] (he : 0<e) {Y : Type*} [CommGroup Y]
    (f : SL(2,ZMod (p^e)) →* Y) (g : SL(2,ZMod (p^e))) : f g^(p^e)=1 := by
  let n := p^e
  let β := (powMonoidHom (α:=Y) n).comp f
  have killed (side : Bool) (t : ZMod n) : β ((shearHom side) (.ofAdd t))=1 := by
    let h := f.comp (shearHom (R:=ZMod n) side)
    have eqn : (Multiplicative.ofAdd t)^n=1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,toAdd_one]
    change h (.ofAdd t)^n=1
    rw [← map_pow,eqn,map_one]
  have all : β.ker=⊤ := local_shears_generate he β.ker (killed true) (killed false)
  exact (show g∈β.ker from all ▸ Subgroup.mem_top _)

private theorem scalar_surjects_kernel {G A : Type} [Group G] [CommGroup A] (ω : FactorSet G A) :
    Nat.card ω.projection.ker=Nat.card A :=
  Nat.card_congr {
    toFun := fun x => x.val.coeff
    invFun := fun a => ⟨ω.scalar a,rfl⟩
    left_inv := fun x => Subtype.ext (ω.scalar_of_base_one x.val x.property)
    right_inv := fun _ => rfl }

private theorem scalar_in_ab_two {e : ℕ} {A : Type} [CommGroup A] [Finite A] (small : Nat.card A≤3)
    (cube : ∀ a : A, a^3=1) (ω : FactorSet SL(2,ZMod (2^e)) A) :
    Function.Injective (Abelianization.of.comp ω.scalar) := by
  let ab : ω.Extension →* Abelianization ω.Extension := Abelianization.of
  let α := ab.comp ω.scalar
  apply (injective_iff_map_eq_one α).mpr
  intro a ha
  by_contra ne
  have order : orderOf a=3 := ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one (cube a))).resolve_left
    (fun e => ne (orderOf_eq_one_iff.mp e))
  have card : Nat.card A=3 := le_antisymm small (order ▸ orderOf_le_card (x:=a))
  let _ : Fact (Nat.card A).Prime := ⟨card ▸ Nat.prime_three⟩
  have ker : α.ker=⊤ := α.ker.eq_bot_or_eq_top_of_prime_card.resolve_left (fun trivial =>
    ne ((Subgroup.mem_bot (x:=a)).mp (trivial ▸ (show a∈α.ker from ha))))
  let π := ω.projection
  have cen : π.ker≤Subgroup.center ω.Extension := by
    intro x hx
    rw [← ω.scalar_of_base_one x hx]
    exact Subgroup.mem_center_iff.mpr (fun d => (ω.scalar_commute _ d).eq.symm)
  have comm : π.ker≤commutator ω.Extension := by
    intro x hx
    rw [← ω.scalar_of_base_one x hx,← Abelianization.ker_of]
    exact (show x.coeff∈α.ker from ker ▸ Subgroup.mem_top _)
  have bound := Ihara.card_ker_dvd_two_of_stemExtension_SL2_ZMod_two_pow _ π
    (fun g => ⟨⟨g,1⟩,rfl⟩) cen comm
  change Nat.card ω.projection.ker∣2 at bound
  rw [scalar_surjects_kernel,card] at bound
  exact (by decide : ¬3∣2) bound

/-- Every cubic factor set on SL₂(ℤ/2^e) is a coboundary for a finite
coefficient group of order at most three. The possible order-two stem
kernel disappears on cubic coefficients. -/
theorem two_power_cubic_primitive {e : ℕ} (he : 0<e) {A : Type} [CommGroup A] [Finite A]
    (small : Nat.card A≤3) (cube : ∀ a : A, a^3=1) (ω : FactorSet SL(2,ZMod (2^e)) A) :
    ∃ t, ω.IsPrimitive t := by
  let π := ω.projection
  let ab : ω.Extension →* Abelianization ω.Extension := Abelianization.of
  let α := ab.comp ω.scalar
  let β := (powMonoidHom (α:=Abelianization ω.Extension) (2^e)).comp ab
  have onto : Function.Surjective π := fun g => ⟨⟨g,1⟩,rfl⟩
  have image (d : ω.Extension) : β d∈α.range := by
    have mem : π (d^(2^e))∈(commutator ω.Extension).map π := by
      rw [map_commutator_eq,MonoidHom.range_eq_top.mpr onto,← _root_.commutator_def,← Abelianization.ker_of]
      change Abelianization.of (π (d^(2^e)))=1
      rw [map_pow,map_pow]
      exact local_abelian_exponent he Abelianization.of _
    obtain ⟨c,hc,eqn⟩ := mem
    let z := d^(2^e)*c⁻¹
    have ker : π z=1 := by change π (d^(2^e)*c⁻¹)=1; rw [map_mul,map_inv,eqn,mul_inv_cancel]
    have van : ab c=1 := by
      change c∈(Abelianization.of (G:=ω.Extension)).ker
      rwa [Abelianization.ker_of]
    refine ⟨z.coeff,?_⟩
    change ab (ω.scalar z.coeff)=(ab d)^(2^e)
    rw [ω.scalar_of_base_one z ker,show z=d^(2^e)*c⁻¹ from rfl,map_mul,map_pow,map_inv,van,inv_one,mul_one]
  let iso := MonoidHom.ofInjective (scalar_in_ab_two small cube ω)
  let γ : ω.Extension →* A := iso.symm.toMonoidHom.comp (β.codRestrict α.range image)
  have power (a : A) : γ (ω.scalar a)=a^(2^e) := by
    apply iso.injective
    change iso (iso.symm _) = iso (a^(2^e))
    rw [iso.apply_symm_apply]
    apply Subtype.ext
    change (ab (ω.scalar a))^(2^e)=α (a^(2^e))
    rw [map_pow]
    rfl
  have three : IsPGroup 3 A := fun a => ⟨1,by simpa only [pow_one] using cube a⟩
  have cp := (show Nat.Coprime 3 2 by decide).pow_right e
  let undo : A ≃* A := { three.powEquiv cp with map_mul' := fun _ _ => mul_pow _ _ _ }
  apply ω.primitive_iff_retraction.mpr
  exact ⟨undo.symm.toMonoidHom.comp γ,fun a => by
    change undo.symm (γ (ω.scalar a))=a
    rw [power]
    exact undo.symm_apply_apply a⟩

end OggCES.J0.CubicDescent

