import OggCES.PrincipalLayerRigidity
import OggCES.DyadicCohomologyCoefficients

/-! # The two-primary constants of the principal congruence field -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open CongruenceFourier Matrix
open scoped MatrixGroups

private def algebraicRoot (a : Mu) : algebraicConstants := ⟨(a.val:ℂ),by
  obtain ⟨k,hk⟩ := a.property
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow (n:=2^k) (by positivity)
  rw [show (a.val:ℂ)^(2^k)=1 from congrArg Units.val hk]
  exact isIntegral_one⟩

private def rootConstant (n : ℕ+) (a : Mu) : principalFixed n :=
  ⟨(constantGenerator (algebraicRoot a)).value,fun g _ ↦ constant_mem_levelOne _ g trivial⟩

private theorem constant_expansion (n : ℕ+) (a : Mu) :
    (rootConstant n a).val.val=HahnSeries.C (a.val:ℂ) := constantGenerator_val _

private theorem rootConstant_ne_zero (n : ℕ+) (a : Mu) : rootConstant n a≠0 := by
  intro eqn
  have e : (rootConstant n a).val.val=0 := congrArg (fun x : principalFixed n ↦ x.val.val) eqn
  rw [constant_expansion] at e
  exact a.val.ne_zero (HahnSeries.C_injective (e.trans (map_zero _).symm))

/-- The canonical embedding of μ into the unit group at each positive principal level. -/
def principalMu (n : ℕ+) : Mu →* (principalFixed n)ˣ where
  toFun a := Units.mk0 (rootConstant n a) (rootConstant_ne_zero n a)
  map_one' := by
    apply Units.ext
    apply Subtype.ext
    apply Subtype.ext
    change (rootConstant n 1).val.val=1
    exact (constant_expansion n 1).trans (map_one _)
  map_mul' a b := by
    apply Units.ext
    apply Subtype.ext
    apply Subtype.ext
    change (rootConstant n (a*b)).val.val=(rootConstant n a).val.val*(rootConstant n b).val.val
    rw [constant_expansion,constant_expansion,constant_expansion]
    exact map_mul _ _ _

theorem principalMu_injective (n : ℕ+) : Function.Injective (principalMu n) := by
  intro a b h
  have e : (rootConstant n a).val.val=(rootConstant n b).val.val :=
    congrArg (fun y : (principalFixed n)ˣ ↦ y.val.val.val) h
  rw [constant_expansion,constant_expansion] at e
  exact Subtype.ext (Units.ext (HahnSeries.C_injective e))

theorem principalMu_sign (n : ℕ+) : principalMu n muSign= -1 := by
  apply Units.ext
  apply Subtype.ext
  apply Subtype.ext
  change (rootConstant n muSign).val.val= -1
  rw [constant_expansion]
  change HahnSeries.C (Γ:=ℚ) (-1:ℂ)= -1
  rw [map_neg,map_one]

theorem principalMu_fixed (n : ℕ+) (g : SL(2,ℤ)) (a : Mu) :
    Units.map (principalAction n g).toMonoidHom (principalMu n a)=principalMu n a := by
  apply Units.ext
  apply Subtype.ext
  exact constant_mem_levelOne (algebraicRoot a) g⁻¹ trivial

end OggCES.J0.DyadicCohomology

