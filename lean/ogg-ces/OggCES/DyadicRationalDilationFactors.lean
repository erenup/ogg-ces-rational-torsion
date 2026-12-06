import OggCES.DyadicGaloisFactorRatio
import OggCES.DyadicPrincipalFactorLaws
import OggCES.DyadicRationalSquareFactors
import OggCES.CubicRationalCyclicDescent

/-! # Rational descent of the normalized eigen-square along the dilation -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CongruenceFourier CubicDescent
open scoped MatrixGroups
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

/-- A translation square and the upper eigenfunction law are enough for rational
descent when the original tower element has rational Fourier coefficients. -/
theorem rational_dilation_of_translation_square {r M : ℕ} [hp : Fact r.Prime] (odd : Odd r)
    (hM : 0 < M) (cop : r.Coprime M) (a : tower) (na : a ≠ 0)
    (rat : ∀ σ : GalQ, towerGalois σ a = a)
    (upper : ∀ g ∈ Gamma0 (r*M), ∃ c : Mu, modularSlash g a = (towerMu c).val*a)
    (root : ∃ y : tower, y^2 = rationalShift hp.out.pos a/a) :
    ∃ (v k : tower) (θ : Gamma0 M →* Mu), v ≠ 0 ∧ k ≠ 0 ∧ a = towerMultiply hp.out.pos v*k^2 ∧
      (∀ g : Gamma0 M, modularGroupAction g.val v = (towerMu (θ g)).val*v) ∧
      (∀ σ : ℂ ≃+* ℂ, coefficientEquiv σ v.val = v.val) ∧ (∀ σ : GalQ, towerGalois σ k = k) := by
  let hr := hp.out.pos
  let x := towerDivide hr a
  have nx : x ≠ 0 := (map_ne_zero (towerDivide hr)).mpr na
  have rx (σ : GalQ) : towerGalois σ x = x := (galois_divide hr σ a).trans (congrArg (towerDivide hr) (rat σ))
  obtain ⟨y, hy⟩ := root
  obtain ⟨b, hb⟩ := translated_root_to_parabolic hr hy
  have nb : b ≠ 0 := by
    intro z
    have nz : modularGroupAction ModularGroup.T x/x ≠ 0 :=
      div_ne_zero ((map_ne_zero (modularGroupAction ModularGroup.T)).mpr nx) nx
    exact nz (hb.symm.trans (by simp [z]))
  obtain ⟨e, m, he, hm, levels, cm, hx, bm⟩ := common_principal_level odd hM cop x b
  let _ : NeZero m := ⟨hm.ne'⟩
  let n := principalLevel r e m
  let X : (principalFixed n)ˣ := Units.mk0 ⟨x, hx⟩ (fun h ↦ nx (congrArg Subtype.val h))
  let Y : (principalFixed n)ˣ := Units.mk0 ⟨b, bm⟩ (fun h ↦ nb (congrArg Subtype.val h))
  have trans : Y^2 = Units.map (principalAction n ModularGroup.T).toMonoidHom X/X := Units.ext (Subtype.ext hb)
  have eig (g : Gamma0 M) (hg : g.val ∈ descentSubgroup M r) :
      ∃ c : Mu, principalMu n c = Units.map (principalAction n g.val).toMonoidHom X/X := by
    obtain ⟨h, hh, rel⟩ := (mem_descentSubgroup_iff_lift hr.ne' g.val⁻¹).mp ((descentSubgroup M r).inv_mem hg)
    obtain ⟨c, hc⟩ := upper h hh
    have constant : towerDivide hr (towerMu c).val = (towerMu c).val := by
      apply Subtype.ext
      change divideHahn hr (towerMu c).val.val = (towerMu c).val.val
      rw [towerMu_expansion]
      exact HahnSeries.embDomainRingHom_C ..
    refine ⟨c, Units.ext (Subtype.ext ?_)⟩
    change (towerMu c).val = modularSlash g.val⁻¹ (towerDivide hr a)/x
    rw [← divide_slash hr rel, hc, map_mul, constant]
    exact (mul_div_cancel_right₀ _ nx).symm
  have dvd := (dvd_mul_left M 4).trans levels
  obtain ⟨v, k, θ, η, fac, law, vl, kl, compat⟩ :=
    principal_arithmetic_factor_data odd he dvd ((dvd_mul_right 4 M).trans levels) cm X ⟨Y, trans⟩ eig
  have fac' : x = v.val.val * k.val.val^2 := congrArg (fun u : (principalFixed n)ˣ ↦ u.val.val) fac
  have nv : v.val.val ≠ 0 := fun t ↦ v.ne_zero (Subtype.ext t)
  have nk : k.val.val ≠ 0 := fun t ↦ k.ne_zero (Subtype.ext t)
  have stable := normalized_factor_ratio_fixed he odd dvd cm x v.val.val k.val.val nv nk
    v.val.property k.val.property fac' rx vl η kl compat
  obtain ⟨w, t, nw, nt, split, action, coeff, fix⟩ := rationalize_eigen_square x _ _ nv nk θ fac' law rx stable
  refine ⟨w, towerMultiply hr t, θ, nw, (map_ne_zero _).mpr nt, ?_, action, coeff, fun σ ↦ ?_⟩
  · change towerDivide hr a = _ at split
    simpa only [towerMultiply_divide, map_mul, map_pow] using congrArg (towerMultiply hr) split
  · rw [galois_multiply, fix]

end OggCES.J0.DyadicCohomology

