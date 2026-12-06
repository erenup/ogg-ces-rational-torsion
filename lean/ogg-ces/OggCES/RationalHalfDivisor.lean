import OggCES.DyadicRationalTwist
import RationalTorsionClasses

/-! # The half-divisor of a rational modular function with even geometric orders -/

noncomputable section
open AlgebraicCurve
namespace ModularCurve
variable (N : ℕ) [NeZero N]
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "Qbar" => AlgebraicClosure ℚ
local notation "ι" => rationalFunctionHom F₀

/-- Dividing the actual principal divisor by two preserves Galois
invariance. Its divisor class is rational and killed by two. -/
theorem exists_fixed_half_divisor_of_even_orders (f : F₀ˣ)
    (even : ∀ v : Place Qbar Fbar, (2:ℤ) ∣ v.ord (ι f.val)) :
    ∃ E : Divisor.degZero (K := Qbar) (F := ↥Fbar),
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • E.val = E.val) ∧
      (∀ v : Place Qbar Fbar, v.ord (ι f.val) = 2 * E.val v) ∧ 2 • Pic0.mk E = 0 := by
  have := hasPrincipalDivisors_modularFunctionFieldBar_unconditional N
  have nz : ι f.val ≠ 0 := (map_ne_zero _).mpr f.ne_zero
  obtain ⟨d,hd,degree⟩ := HasPrincipalDivisors.exists_divisor (K := Qbar) (ι f.val) nz
  let e := d.mapRange (fun z ↦ z / 2) (Int.zero_ediv _)
  have orders (v : Place Qbar Fbar) : v.ord (ι f.val) = 2 * e v := by
    change v.ord (ι f.val) = 2 * (d v / 2)
    rw [hd]
    exact (Int.mul_ediv_cancel' (even v)).symm
  have he : e + e = d := by
    ext v
    change e v + e v = d v
    rw [hd,orders,two_mul]
  have degree_e : Divisor.degree e = 0 := by
    have t := congrArg Divisor.degree he
    rw [map_add,degree] at t
    omega
  let E : Divisor.degZero (K := Qbar) (F := ↥Fbar) := ⟨e,Divisor.mem_degZero.mpr degree_e⟩
  refine ⟨E,?_,orders,?_⟩
  · intro σ
    let a := arithmeticGalois F₀ σ
    have fixed : a • (ι f.val) = ι f.val :=
      (mem_range_rationalFunctionHom_iff F₀ (ι f.val)).mp ⟨f.val,rfl⟩ σ
    ext v
    rw [SemilinearAut.divisor_smul_apply]
    change d (a⁻¹ • v) / 2 = d v / 2
    rw [hd,hd]
    have h := SemilinearAut.ord_smul a (a⁻¹ • v) (ι f.val)
    rw [smul_inv_smul,fixed] at h
    exact congrArg (fun n : ℤ ↦ n / 2) h.symm
  · rw [two_nsmul,← Pic0.mk_add]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change Divisor.IsPrincipal (e+e)
    exact ⟨ι f.val,nz,fun v ↦ (DFunLike.congr_fun he v).trans (hd v)⟩

end ModularCurve
