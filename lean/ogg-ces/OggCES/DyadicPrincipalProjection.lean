import OggCES.DyadicCongruenceProjection
import OggCES.PrincipalActionExactKernel

/-! # The finite projective action on the actual principal function field -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CongruenceFourier CubicCharacter
open scoped MatrixGroups

private theorem pair_eq_iff {r e M m : ℕ} (cop : r.Coprime m) (g h : Gamma0 M) :
    pairReduction r e M m g=pairReduction r e M m h ↔
      reduceOn M (r^e*m) g=reduceOn M (r^e*m) h := by
  constructor
  · intro eqn
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (g.val i j:ZMod (r^e*m))=(h.val i j:ZMod (r^e*m))
    apply (ZMod.chineseRemainder (cop.pow_left e)).injective
    rw [map_intCast,map_intCast]
    exact Prod.ext (congrArg (fun z : productGroup r e M m ↦ z.1 i j) eqn)
      (congrArg (fun z : productGroup r e M m ↦ z.2.val i j) eqn)
  · intro eqn
    have descend {d : ℕ} (div : d∣r^e*m) : reduceOn M d g=reduceOn M d h := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      have eqv : (g.val i j:ZMod (r^e*m))=(h.val i j:ZMod (r^e*m)) :=
        congrArg (fun z : SL(2,ZMod (r^e*m)) ↦ z i j) eqn
      change (g.val i j:ZMod d)=(h.val i j:ZMod d)
      simpa only [map_intCast] using congrArg (ZMod.castHom div (ZMod d)) eqv
    exact Prod.ext (descend (dvd_mul_right ..)) (Subtype.ext (descend (dvd_mul_left ..)))

theorem levelProjection_eq_one_iff {r e M m : ℕ} (cop : r.Coprime m) (g : Gamma0 M) :
    levelProjection r e M m g=1 ↔ reduceOn M (r^e*m) g=1 ∨ reduceOn M (r^e*m) g= -1 := by
  let f := pairReduction r e M m
  have neg : f (negativeId M)=diagonalSign r e M m := Prod.ext (imageSign_value M (r^e)) rfl
  change projectivize r e M m (f g)=1 ↔ _
  have ker : projectivize r e M m (f g)=1 ↔ f g∈diagonalSigns r e M m := QuotientGroup.eq_one_iff _
  rw [ker]
  change (f g=1 ∨ f g=diagonalSign r e M m) ↔ _
  rw [← map_one f,← neg]
  have sg : reduceOn M (r^e*m) (negativeId M)= -1 := imageSign_value M _
  exact (or_congr (pair_eq_iff cop g 1) (pair_eq_iff cop g (negativeId M))).trans (by rw [map_one,sg])

def principalLevel (r e m : ℕ) [hp : Fact r.Prime] [NeZero m] : ℕ+ :=
  ⟨r^e*m,Nat.mul_pos (pow_pos hp.out.pos _) (Nat.pos_of_ne_zero (NeZero.ne m))⟩

variable {r e M m : ℕ} [Fact r.Prime] [NeZero m]

private def arithmeticAction (r e M m : ℕ) [Fact r.Prime] [NeZero m] :=
  (principalAction (principalLevel r e m)).comp (Gamma0 M).subtype

private theorem arithmetic_kernel (cop : r.Coprime m) (g : Gamma0 M) :
    arithmeticAction r e M m g=1 ↔ levelProjection r e M m g=1 :=
  (principalAction_eq_one_iff _ g.val).trans (levelProjection_eq_one_iff cop g).symm

/-- Geometric slash action of Q on the full arithmetic congruence field at rᵉm. -/
def projectiveSlash (he : 0<e) (dvd : M∣m) (cop : r.Coprime m) :
    projectiveProduct r e M m →* (principalFixed (principalLevel r e m) ≃+* principalFixed (principalLevel r e m)) :=
  let ρ := levelProjection r e M m
  let onto := levelProjection_surjective he dvd cop
  ρ.liftOfRightInverse (Function.surjInv onto) (Function.surjInv_eq onto)
    ⟨arithmeticAction r e M m,fun g hg ↦ (arithmetic_kernel cop g).mpr hg⟩

theorem projectiveSlash_projection (he : 0<e) (dvd : M∣m) (cop : r.Coprime m) (g : Gamma0 M) :
    projectiveSlash he dvd cop (levelProjection r e M m g)=principalAction (principalLevel r e m) g.val := by
  let ρ := levelProjection r e M m
  let onto := levelProjection_surjective he dvd cop
  let f := arithmeticAction r e M m
  have hk : ρ.ker≤f.ker := fun t ht ↦ (arithmetic_kernel cop t).mpr ht
  exact DFunLike.congr_fun (ρ.liftOfRightInverse_comp (Function.surjInv onto) (Function.surjInv_eq onto) ⟨f,hk⟩) g

theorem projectiveSlash_injective (he : 0<e) (dvd : M∣m) (cop : r.Coprime m) :
    Function.Injective (projectiveSlash he dvd cop) := by
  apply (injective_iff_map_eq_one (projectiveSlash he dvd cop)).mpr
  intro q hq
  obtain ⟨g,rfl⟩ := levelProjection_surjective he dvd cop q
  exact (arithmetic_kernel cop g).mp ((projectiveSlash_projection he dvd cop g).symm.trans hq)

end OggCES.J0.DyadicCohomology

