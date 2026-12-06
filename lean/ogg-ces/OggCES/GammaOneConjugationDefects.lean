import OggCES.GammaOnePrincipalCharacterValues
import OggCES.GammaOneCharacterExtension
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Congruence of conjugation differences forces invariance at a prime level -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open CongruenceSubgroup ModularGroup OggCES.J1.Dilation
open scoped MatrixGroups

private theorem kernel_fixed_of_extensions {D G A : Type*} [Group D] [Group G] [CommGroup A]
    (π : D →* G) (surj : Function.Surjective π) (perfect : commutator G = ⊤) (χ : π.ker →* A)
    (extensions : ∀ d : D, ∃ η : D →* A, ∀ k : π.ker,
      η k.val = χ (MulAut.conjNormal d k) / χ k) :
    ∀ (d : D) (k : π.ker), χ (MulAut.conjNormal d k) = χ k := by
  let changeBy (d : D) (k : π.ker) := χ (MulAut.conjNormal d k) / χ k
  have central (d b : D) (k : π.ker) : changeBy d (MulAut.conjNormal b k) = changeBy d k := by
    obtain ⟨η,law⟩ := extensions d
    change χ (MulAut.conjNormal d (MulAut.conjNormal b k)) / _ = χ (MulAut.conjNormal d k) / _
    rw [← law,← law,MulAut.conjNormal_apply,map_mul,map_mul,map_inv]
    exact mul_inv_cancel_comm _ _
  intro d k
  let δ : D →* A := {
    toFun b := changeBy b k
    map_one' := by change χ (MulAut.conjNormal 1 k) / χ k = 1; simp
    map_mul' a b := by
      have eqn : MulAut.conjNormal (a*b) k = MulAut.conjNormal a (MulAut.conjNormal b k) := by
        rw [map_mul]; rfl
      change χ (MulAut.conjNormal (a*b) k) / χ k = changeBy a k * changeBy b k
      rw [eqn,← central a b k]
      dsimp only [changeBy]
      exact (div_mul_div_cancel _ _ _).symm }
  have ker : π.ker ≤ δ.ker := by
    intro b hb
    let l : π.ker := ⟨b,hb⟩
    have h : MulAut.conjNormal b k = l*k*l⁻¹ := Subtype.ext rfl
    change χ (MulAut.conjNormal b k) / χ k = 1
    rw [h,map_mul,map_mul,map_inv,mul_inv_cancel_comm,div_self']
  let η := π.liftOfSurjective surj ⟨δ,ker⟩
  have law (b : D) : η (π b) = δ b := MonoidHom.liftOfRightInverse_comp_apply ..
  have all := Abelianization.commutator_subset_ker η
  rw [perfect] at all
  change _ = _
  exact div_eq_one.mp ((law d).symm.trans (η.mem_ker.mp (all (Subgroup.mem_top (π d)))))

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A]

/-- The ratio between a conjugate of a principal-level character and the
original character. -/
def conjugationDifference (χ : Gamma p →* A) (d : SL(2,ℤ)) : Gamma p →* A :=
  letI := Gamma_normal p
  (χ.comp (MulAut.conjNormal d).toMonoidHom) / χ

/-- Step 4 of the prime-level descent. Finite congruence periods for the
individual conjugation differences suffice; no uniform period for χ is needed. -/
theorem invariant_of_congruence_differences (large : 5 ≤ p) {n : ℕ} (cop : p.Coprime n)
    (χ : Gamma p →* A) (tors : ∀ k, (χ k)^n=1)
    (period : ∀ d : SL(2,ℤ), ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t → conjugationDifference χ d k = 1) :
    Invariant χ := by
  let π := OggCES.CDT.Ihara.reduction p
  have prime := (Fact.out : p.Prime)
  have surj : Function.Surjective π := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_eq_map]
    apply OggCES.CDT.Ihara.reduction_eq_top (n:=1) prime.not_dvd_one
    exact (OggCES.CDT.width_dvd_iff _ _).mpr (fun _ ↦ Subgroup.mem_top _)
  have perf : Group.IsPerfect SL(2,ZMod p) :=
    (congrArg (fun m : ℕ ↦ Group.IsPerfect SL(2,ZMod m)) (pow_one p)).mp
      (Ihara.isPerfect_SL2_ZMod_prime_pow prime large (n:=1) one_ne_zero)
  apply kernel_fixed_of_extensions π surj perf.commutator_eq_top χ
  intro d
  obtain ⟨t,ht,h⟩ := period d
  have incl : Gamma (p^1) ≤ Gamma p := by rw [pow_one]
  have upper : Gamma p ≤ Gamma1 p := by
    intro b hb
    obtain ⟨aa,_,cc,dd⟩ := Gamma_mem.mp hb
    exact (Gamma1_mem p b).mpr ⟨aa,dd,cc⟩
  let b := conjugationDifference χ d
  have bn (k : Gamma p) : (b k)^n=1 := by
    let := Gamma_normal p
    change (χ (MulAut.conjNormal d k) / χ k)^n=1
    rw [div_pow,tors,tors,div_self']
  obtain ⟨η,e,_⟩ := extend_congruence_character (k:=1) (by decide) (dvd_refl p) cop incl upper b bn ht h
  exact ⟨η,e⟩

end OggCES.J1.PrincipalCharacter

