import OggCES.CDTIharaReduction
import Mathlib.GroupTheory.Abelianization.Defs
import Theorems.Thm_Ihara_hasTrivialSchurMultiplier_SL2_ZMod_prime
import Theorems.Thm_Ihara_isPerfect_SL2_ZMod_prime_pow
import P2M.Sol.S_Ihara_commutator_eq_top_and_hasTrivialSchurMultiplier_SL2_ZMod

/-! # Invariant characters of the principal subgroup at prime level -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open Subgroup CongruenceSubgroup Matrix ModularGroup
open scoped MatrixGroups

universe u v

/-- Over a perfect quotient with trivial Schur multiplier, a conjugation-invariant
kernel character extends to the ambient group with the same target. -/
theorem extend_kernel_character {D G : Type u} [Group D] [Group G] {A : Type v} [CommGroup A]
    (π : D →* G) (onto : Function.Surjective π) (perfect : commutator G = ⊤)
    (schur : Ihara.HasTrivialSchurMultiplier G) (χ : π.ker →* A)
    (inv : ∀ (d : D) (k : π.ker), χ ⟨d*k.val*d⁻¹,π.normal_ker.conj_mem _ k.property d⟩ = χ k) :
    ∃ ψ : D →* A, ∀ k : π.ker, ψ k.val = χ k := by
  let H := χ.ker.map π.ker.subtype
  let : H.Normal := ⟨by
    rintro _ ⟨k,hk,rfl⟩ d
    exact ⟨⟨_,π.normal_ker.conj_mem _ k.property d⟩,(inv d k).trans hk,rfl⟩⟩
  let E := D ⧸ H
  let q : D →* E := QuotientGroup.mk' H
  have le : H ≤ π.ker := by rintro _ ⟨k,_,rfl⟩; exact k.property
  let φ : E →* G := QuotientGroup.lift H π le
  have eval (d : D) : φ (q d) = π d := rfl
  have surj : Function.Surjective φ := by
    intro g
    obtain ⟨d,rfl⟩ := onto g
    exact ⟨q d,eval d⟩
  have centered : φ.ker ≤ center E := by
    intro e he
    obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective H e
    have hd : d ∈ π.ker := he
    let k : π.ker := ⟨d,hd⟩
    apply mem_center_iff.mpr
    intro b
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H b
    let z : π.ker := ⟨a*d*a⁻¹,π.normal_ker.conj_mem d hd a⟩
    have eqn : χ z = χ k := inv a k
    have hz : (a*d*a⁻¹)*d⁻¹ ∈ H := ⟨z*k⁻¹,by change χ (z*k⁻¹) = 1; rw [map_mul,map_inv,eqn,mul_inv_cancel],rfl⟩
    have comm : q ((a*d*a⁻¹)*d⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    simp only [map_mul,map_inv] at comm
    change q a*q d = q d*q a
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp comm))
  let ab : D →* Abelianization D := Abelianization.of
  let α := ab.comp π.ker.subtype
  have derived : (commutator D).map π = ⊤ := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr onto,← _root_.commutator_def,perfect]
  have abKer : ab.ker = commutator D := Abelianization.ker_of D
  have cover : Function.Surjective α := by
    intro a
    obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective (commutator D) a
    have mem : π d ∈ (commutator D).map π := derived ▸ mem_top _
    obtain ⟨c,hc,eqn⟩ := mem
    have ac : ab c = 1 := ab.mem_ker.mp (abKer ▸ hc)
    refine ⟨⟨d*c⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,eqn,mul_inv_cancel]⟩,?_⟩
    change ab (d*c⁻¹) = ab d
    rw [map_mul,map_inv,ac,inv_one,mul_one]
  have ker : α.ker ≤ χ.ker := by
    intro k hk
    have kd : k.val ∈ commutator D := abKer ▸ hk
    have im := mem_map_of_mem q kd
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective H),← _root_.commutator_def] at im
    have one := P2MW.S_Ihara_commutator_eq_top_and_hasTrivialSchurMultiplier_SL2_ZMod.Ihara.eq_one_of_perfect_of_hasTrivialSchurMultiplier
      perfect schur φ surj centered (show q k.val ∈ φ.ker from k.property) im
    obtain ⟨b,hb,h⟩ := (QuotientGroup.eq_one_iff k.val).mp one
    exact (Subtype.ext h : b=k) ▸ hb
  let χ₀ := α.liftOfSurjective cover ⟨χ,ker⟩
  have onKer (k : π.ker) : χ₀ (α k) = χ k := MonoidHom.liftOfRightInverse_comp_apply ..
  exact ⟨χ₀.comp ab,onKer⟩

/-- Invariant characters of Γ(p) all extend, including characters for which
no finite congruence period is available. -/
theorem extend_invariant_character {p : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    {A : Type*} [CommGroup A] (χ : Gamma p →* A)
    (inv : ∀ (d : SL(2,ℤ)) (k : Gamma p),
      χ ⟨d*k.val*d⁻¹,(Gamma_normal p).conj_mem _ k.property d⟩ = χ k) :
    ∃ ψ : SL(2,ℤ) →* A, ∀ k : Gamma p, ψ k.val = χ k := by
  have prime := (Fact.out : p.Prime)
  have onto : Function.Surjective (OggCES.CDT.Ihara.reduction p) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_eq_map]
    apply OggCES.CDT.Ihara.reduction_eq_top (n:=1) prime.not_dvd_one
    apply (OggCES.CDT.width_dvd_iff _ _).mpr
    intro g
    exact mem_top _
  have perf : Group.IsPerfect SL(2,ZMod p) := by
    exact (congrArg (fun m : ℕ ↦ Group.IsPerfect SL(2,ZMod m)) (pow_one p)).mp
      (Ihara.isPerfect_SL2_ZMod_prime_pow prime large (n:=1) one_ne_zero)
  exact extend_kernel_character (OggCES.CDT.Ihara.reduction p) onto perf.commutator_eq_top
    (Ihara.hasTrivialSchurMultiplier_SL2_ZMod_prime prime large) χ inv

end OggCES.J1.PrincipalCharacter

