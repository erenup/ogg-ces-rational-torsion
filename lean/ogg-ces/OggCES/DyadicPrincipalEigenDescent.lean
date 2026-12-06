import OggCES.DyadicPrincipalProjection
import OggCES.DyadicPrincipalRoots
import OggCES.DyadicModularEigenDescent
import OggCES.GammaZeroArithmeticField

/-! # The square-class argument on the actual congruence function field -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CongruenceFourier
open scoped MatrixGroups
attribute [local instance] Units.mulDistribMulActionRight

variable {r e M m : ℕ} [Fact r.Prime] [NeZero m]

/-- Fixed functions for Q in the principal layer are exactly the Γ₀(M)-invariants. -/
theorem projective_fixed_iff (he : 0<e) (dvd : M∣m) (cop : r.Coprime m)
    (x : principalFixed (principalLevel r e m)) :
    (∀ q, projectiveSlash he dvd cop q x=x) ↔ x.val∈slashFixed (Gamma0 M) := by
  constructor
  · intro fix g hg
    let h : Gamma0 M := ⟨g⁻¹,(Gamma0 M).inv_mem hg⟩
    have eqn := fix (levelProjection r e M m h)
    rw [projectiveSlash_projection] at eqn
    have v : modularSlash (g⁻¹)⁻¹ x.val=x.val := congrArg Subtype.val eqn
    simpa only [inv_inv] using v
  · intro hx q
    obtain ⟨g,rfl⟩ := levelProjection_surjective he dvd cop q
    rw [projectiveSlash_projection]
    exact Subtype.ext (hx g.val⁻¹ ((Gamma0 M).inv_mem g.property))

/-- The fixed-field description of Step 1, using the two-coordinate
function field of the actual level-M curve over the algebraic constants. -/
theorem projective_fixed_field (he : 0<e) (hM : 0<M) (dvd : M∣m) (cop : r.Coprime m)
    (x : principalFixed (principalLevel r e m)) :
    (∀ q, projectiveSlash he dvd cop q x=x) ↔
      x.val.val ∈ (GlobalTate.field algebraicConstants M hM.ne').toSubfield.map (algebraicAt one_pos) := by
  rw [projective_fixed_iff,← gammaZero_arithmetic_field hM]
  exact ⟨fun hx ↦ ⟨x.val,hx,rfl⟩,fun ⟨y,hy,ey⟩ ↦ (show y=x.val from Subtype.ext ey) ▸ hy⟩

/-- The geometric factorization of Step 2 of D2. Both resulting functions
live at the original principal level, and the character factors through Q. -/
theorem principal_eigenfunction_times_square (odd : Odd r) (he : 0<e)
    (dvd : M∣m) (four : 4∣m) (cop : r.Coprime m)
    (x : (principalFixed (principalLevel r e m))ˣ)
    (translation : ∃ y : (principalFixed (principalLevel r e m))ˣ,
      y^2=Units.map (principalAction (principalLevel r e m) ModularGroup.T).toMonoidHom x/x)
    (eigen : ∀ g : Gamma0 M, g.val∈descentSubgroup M r → ∃ a : Mu,
      principalMu (principalLevel r e m) a=Units.map (principalAction (principalLevel r e m) g.val).toMonoidHom x/x) :
    ∃ (v k : (principalFixed (principalLevel r e m))ˣ) (θ : projectiveProduct r e M m →* Mu),
      x=v*k^2 ∧ ∀ g : Gamma0 M, Units.map (principalAction (principalLevel r e m) g.val).toMonoidHom v=
        principalMu (principalLevel r e m) (θ (levelProjection r e M m g))*v := by
  let n := principalLevel r e m
  let _ : MulSemiringAction (projectiveProduct r e M m) (principalFixed n) :=
    MulSemiringAction.compHom (principalFixed n) (projectiveSlash he dvd cop)
  let _ : FaithfulSMul (projectiveProduct r e M m) (principalFixed n) :=
    ⟨fun h ↦ projectiveSlash_injective he dvd cop (RingEquiv.ext h)⟩
  let actionUnits : MulDistribMulAction (projectiveProduct r e M m) (principalFixed n)ˣ := Units.mulDistribMulActionRight
  let _ : SMul (projectiveProduct r e M m) (principalFixed n)ˣ := actionUnits.toMulAction.toSMul
  have act (g : Gamma0 M) (u : (principalFixed n)ˣ) :
      (levelProjection r e M m g • u : (principalFixed n)ˣ)=Units.map (principalAction n g.val).toMonoidHom u :=
    Units.ext (RingEquiv.congr_fun (projectiveSlash_projection he dvd cop g) u.val)
  have fixed (q : projectiveProduct r e M m) (a : Mu) : q • principalMu n a=principalMu n a := by
    obtain ⟨g,rfl⟩ := levelProjection_surjective he dvd cop q
    exact (act g _).trans (principalMu_fixed n g.val a)
  have atT : ∃ y : (principalFixed n)ˣ, y^2=levelProjection r e M m (levelTranslation M) • x/x := by
    rw [act]
    exact translation
  have atB (h : borelProduct (r:=r) he M m) : ∃ a : Mu, principalMu n a=h.val • x/x := by
    obtain ⟨g,eg⟩ := levelProjection_surjective he dvd cop h.val
    rw [← eg,act]
    exact eigen g ((levelProjection_mem_borel he g).mp (eg ▸ h.property))
  obtain ⟨v,k,θ,decomp,law⟩ := modular_eigenfunction_times_square odd he (Nat.pos_of_ne_zero (NeZero.ne m))
    dvd four cop (principalMu n) (principalMu_injective n) (principalMu_sign n) fixed x atT atB
  exact ⟨v,k,θ,decomp,fun g ↦ (act g v).symm.trans (law _)⟩

end OggCES.J0.DyadicCohomology

