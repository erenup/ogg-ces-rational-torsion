import OggCES.DyadicPrincipalEigenDescent
import OggCES.DyadicEigenNormalization

/-! # The normalized square factor on the actual principal congruence field -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open CongruenceFourier CongruenceSubgroup CubicCharacter DyadicCharacter
attribute [local instance] Units.mulDistribMulActionRight

/-- Steps 2 and 3 of D2 on the principal layer. The residual character on
the complementary factor is trivial or the actual quartic eta character. -/
theorem principal_normalized_eigen_factors {r e M m : ℕ} [Fact r.Prime] [NeZero m]
    (odd : Odd r) (he : 0<e) (dvd : M∣m) (four : 4∣m) (cop : r.Coprime m)
    (x : (principalFixed (principalLevel r e m))ˣ)
    (translation : ∃ y : (principalFixed (principalLevel r e m))ˣ,
      y^2=Units.map (principalAction (principalLevel r e m) ModularGroup.T).toMonoidHom x/x)
    (eigen : ∀ g : Gamma0 M, g.val∈descentSubgroup M r → ∃ a : Mu,
      principalMu (principalLevel r e m) a=Units.map (principalAction (principalLevel r e m) g.val).toMonoidHom x/x) :
    ∃ (v k : (principalFixed (principalLevel r e m))ˣ) (θ : projectiveProduct r e M m →* Mu)
      (κ : borelProduct (r:=r) he M m →* Mu) (ψ : levelImage M m →* Mu),
      x=v*k^2 ∧
      (∀ q : projectiveProduct r e M m, Units.map (projectiveSlash he dvd cop q).toMonoidHom v=principalMu (principalLevel r e m) (θ q)*v) ∧
      (∀ h : borelProduct (r:=r) he M m, Units.map (projectiveSlash he dvd cop h.val).toMonoidHom k/k=principalMu (principalLevel r e m) (κ h)) ∧
      (∀ g : Gamma0 M, (ψ ((reduceOn M m).rangeRestrict g)).val=etaSixCharacter g.val) ∧
      (κ.comp (imageInBorel he M m)=1 ∨ κ.comp (imageInBorel he M m)=ψ) := by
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
  obtain ⟨v,k,θ,fac,law⟩ := principal_eigenfunction_times_square odd he dvd four cop x translation eigen
  have lq (q : projectiveProduct r e M m) : q • v=principalMu n (θ q)*v := by
    obtain ⟨g,rfl⟩ := levelProjection_surjective he dvd cop q
    exact (act g v).trans (law g)
  have eb (h : borelProduct (r:=r) he M m) : ∃ a : Mu, principalMu n a=h.val • x/x := by
    obtain ⟨g,eg⟩ := levelProjection_surjective he dvd cop h.val
    rw [← eg,act]
    exact eigen g ((levelProjection_mem_borel he g).mp (eg ▸ h.property))
  have fixed (q : projectiveProduct r e M m) (a : Mu) : q • principalMu n a=principalMu n a := by
    obtain ⟨g,rfl⟩ := levelProjection_surjective he dvd cop q
    exact (act g _).trans (principalMu_fixed n g.val a)
  obtain ⟨ψ,sg,eta⟩ := image_quartic_eta_character M m four
  obtain ⟨w,t,θ',κ,fac',law',klaw,norm⟩ := normalized_eigen_factors he (Nat.pos_of_ne_zero (NeZero.ne m))
    (principalMu n) (principalMu_injective n) (principalMu_sign n) fixed ψ sg x v k fac θ lq eb
  exact ⟨w,t,θ',κ,ψ,fac',law',klaw,eta,norm⟩

end OggCES.J0.DyadicCohomology

