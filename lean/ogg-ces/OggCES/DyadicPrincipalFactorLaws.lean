import OggCES.DyadicPureFactorRigidity
import OggCES.DyadicDeterminantEta

/-! # Transformation of both factors on the integral matrix lifts -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CongruenceFourier CubicCharacter DyadicCharacter
open scoped MatrixGroups
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

theorem principal_arithmetic_factor_data {r e M m : ℕ} [Fact r.Prime] [NeZero m]
    (odd : Odd r) (he : 0 < e) (dvd : M ∣ m) (four : 4 ∣ m) (cop : r.Coprime m)
    (x : (principalFixed (principalLevel r e m))ˣ)
    (translation : ∃ y : (principalFixed (principalLevel r e m))ˣ,
      y^2 = Units.map (principalAction (principalLevel r e m) ModularGroup.T).toMonoidHom x/x)
    (eigen : ∀ g : Gamma0 M, g.val ∈ descentSubgroup M r → ∃ a : Mu,
      principalMu (principalLevel r e m) a = Units.map (principalAction (principalLevel r e m) g.val).toMonoidHom x/x) :
    ∃ (v k : (principalFixed (principalLevel r e m))ˣ) (θ η : Gamma0 M →* Mu),
      x = v*k^2 ∧
      (∀ g : Gamma0 M, modularGroupAction g.val v.val.val = (towerMu (θ g)).val * v.val.val) ∧
      (∀ g : Gamma0 M, g.val ∈ Gamma m → modularGroupAction g.val v.val.val = v.val.val) ∧
      (∀ g : Gamma0 M, g.val ∈ Gamma (r^e) → modularGroupAction g.val k.val.val = (towerMu (η g)).val * k.val.val) ∧
      (∀ (σ : GalQ) (g h : Gamma0 M), determinantConjugate (levelDeterminant (principalLevel r e m) σ) g.val h.val →
        muTransport (complexLift σ).toRingEquiv (η g) = η h) := by
  let n := principalLevel r e m
  obtain ⟨v, k, θ, κ, ψ, fac, vl, kl, eta, norm⟩ :=
    principal_normalized_eigen_factors odd he dvd four cop x translation eigen
  let θ' := θ.comp (levelProjection r e M m)
  let η := (κ.comp (imageInBorel he M m)).comp (reduceOn M m).rangeRestrict
  have vlaw (g : Gamma0 M) : modularGroupAction g.val v.val.val = (towerMu (θ' g)).val * v.val.val := by
    have eg := vl (levelProjection r e M m g)
    rw [projectiveSlash_projection] at eg
    exact congrArg (fun u : (principalFixed n)ˣ ↦ u.val.val) eg
  refine ⟨v, k, θ', η, fac, vlaw, ?_, ?_, ?_⟩
  · intro g hg
    have eh : θ' g = 1 := by
      change θ (levelProjection r e M m g) = 1
      rw [projection_pure_local g hg]
      exact DFunLike.congr_fun (projective_character_local he odd θ) _
    rw [vlaw, eh, map_one, Units.val_one, one_mul]
  · intro g hg
    let q := imageInBorel (r:=r) he M m ((reduceOn M m).rangeRestrict g)
    have eqn : q.val = levelProjection r e M m g := (projection_pure_image g hg).symm
    have eg := congrArg (fun u : (principalFixed n)ˣ ↦ u*k) (kl q)
    change (Units.map (projectiveSlash he dvd cop q.val).toMonoidHom k/k)*k = _ at eg
    rw [div_mul_cancel, eqn, projectiveSlash_projection] at eg
    exact congrArg (fun u : (principalFixed n)ˣ ↦ u.val.val) eg
  · intro σ g h rel
    rcases norm with trivial | quartic
    · have eqn (a : Gamma0 M) : η a = 1 := DFunLike.congr_fun trivial _
      rw [eqn, eqn, map_one]
    · have eqn (a : Gamma0 M) : (η a).val = etaSixCharacter a.val := by
        change ((κ.comp (imageInBorel he M m)) ((reduceOn M m).rangeRestrict a)).val = _
        rw [quartic]
        exact eta a
      apply Subtype.ext
      apply Units.ext
      change complexLift σ ((η g).val : ℂ) = ((η h).val : ℂ)
      rw [eqn, eqn]
      exact eta_six_determinant_galois (four.trans (dvd_mul_left _ _)) σ rel

end OggCES.J0.DyadicCohomology

