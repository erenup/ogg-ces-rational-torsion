import OggCES.GammaOneTrivialDiamondPrimary
import OggCES.GammaOneDiamondAction
import OggCES.GammaOnePrimeGlobalAssembly
import OggCES.PrimaryQuotientRepresentation

/-! # The diamond action on level-prime torsion modulo rational cusp differences -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve
variable (p : ℕ) [Fact p.Prime]

private def rationalDiamond (a : (ZMod p)ˣ) : rationalJOne p →+ rationalJOne p where
  toFun z := ⟨Diamond.pointAction p a • z.val,fun σ ↦ by
    change arithmeticGalois (x1FunctionField p) σ • (Diamond.pointAction p a • z.val) =
      Diamond.pointAction p a • z.val
    rw [← mul_smul,(Diamond.galois_commutes p σ a).eq,mul_smul]
    exact congrArg (Diamond.pointAction p a • ·) (z.property σ)⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add _ x.val y.val)

private def cuspImage (a : (ZMod p)ˣ) (v : RationalCusp p) : RationalCusp p :=
  ⟨Diamond.pointAction p a • v.val,Diamond.rational_cusp_image p a v.val v.property.1 v.property.2⟩

private theorem diamond_difference (a : (ZMod p)ˣ) (v w : RationalCusp p) :
    rationalDiamond p a (invariantClass p (cuspDifference p v w)) =
      invariantClass p (cuspDifference p (cuspImage p a v) (cuspImage p a w)) := by
  apply Subtype.ext
  change Diamond.pointAction p a • Pic0.mk (cuspDifference p v w).val = Pic0.mk _
  rw [SemilinearAut.pic0_smul_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change Diamond.pointAction p a • (Finsupp.single v.val (1:ℤ)-Finsupp.single w.val 1) =
    Finsupp.single (Diamond.pointAction p a • v.val) 1 - Finsupp.single (Diamond.pointAction p a • w.val) 1
  rw [smul_sub,SemilinearAut.smul_single,SemilinearAut.smul_single]

private theorem stable_differences (a : (ZMod p)ˣ) :
    rationalCuspDifferences p ≤ (rationalCuspDifferences p).comap (rationalDiamond p a) := by
  rw [rationalCuspDifferences,AddSubgroup.closure_le]
  rintro _ ⟨v,w,rfl⟩
  exact AddSubgroup.subset_closure ⟨cuspImage p a v,cuspImage p a w,diamond_difference p a v w⟩

private def rationalAction : (ZMod p)ˣ →* AddMonoid.End (rationalJOne p) where
  toFun := rationalDiamond p
  map_one' := by
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    change Diamond.pointAction p 1 • z.val = z.val
    rw [Diamond.pointAction_one,one_smul]
  map_mul' a b := by
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    change Diamond.pointAction p (a*b) • z.val = Diamond.pointAction p a • (Diamond.pointAction p b • z.val)
    rw [Diamond.pointAction_mul,mul_smul]

private theorem rational_sign : rationalAction p (-1)=1 := by
  apply AddMonoidHom.ext
  intro z
  apply Subtype.ext
  change Diamond.pointAction p (-1) • z.val = z.val
  rw [Diamond.pointAction_neg,Diamond.pointAction_one,one_smul]

/-- Rational p-primary torsion on J₁(p) modulo the cusp differences it contains. -/
abbrev levelPrimaryQuotient := PrimaryQuotient.PrimaryMod p (rationalCuspDifferences p)

/-- The action of an arbitrary diamond on the level-primary quotient. -/
def levelQuotientDiamond : (ZMod p)ˣ →* AddMonoid.End (levelPrimaryQuotient p) :=
  PrimaryQuotient.action p (rationalCuspDifferences p) (rationalAction p) (stable_differences p)

/-- Project an actual rational primary point into the quotient. -/
def levelPrimaryClass : AddCommGroup.primaryComponent (rationalJOne p) p →+ levelPrimaryQuotient p :=
  PrimaryQuotient.projection p (rationalCuspDifferences p)

theorem levelPrimaryClass_surjective : Function.Surjective (levelPrimaryClass p) :=
  PrimaryQuotient.projection_surjective p (rationalCuspDifferences p)

/-- The quotient diamond is induced by the actual diamond action on geometric points. -/
theorem levelQuotientDiamond_class (a : (ZMod p)ˣ) (z y : AddCommGroup.primaryComponent (rationalJOne p) p)
    (eqn : Diamond.pointAction p a • z.val.val = y.val.val) :
    levelQuotientDiamond p a (levelPrimaryClass p z) = levelPrimaryClass p y :=
  PrimaryQuotient.action_projection p (rationalCuspDifferences p) (rationalAction p)
    (stable_differences p) a z y (Subtype.ext eqn)

theorem levelQuotientDiamond_sign : levelQuotientDiamond p (-1) = 1 :=
  PrimaryQuotient.action_eq_one p _ (rationalAction p) (stable_differences p) (rational_sign p)

private theorem units_trace (large : 5 ≤ p) (z : AddCommGroup.primaryComponent (rationalJOne p) p) :
    ∑ d : (ZMod p)ˣ, Diamond.pointAction p d • z.val.val = 0 := by
  classical
  apply Eq.trans _ (level_primary_diamond_trace_zero large z.val z.property)
  apply Finset.sum_bij (fun d _ ↦ d.val.val)
  · intro d _
    exact Finset.mem_Ico.mpr ⟨ZMod.val_pos.mpr (Units.ne_zero d),ZMod.val_lt _⟩
  · intro a _ b _ e
    exact Units.ext (ZMod.val_injective p e)
  · intro d hd
    have h := Finset.mem_Ico.mp hd
    have cop : d.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h.1 h.2)).symm
    exact ⟨ZMod.unitOfCoprime d cop,Finset.mem_univ _,ZMod.val_natCast_of_lt h.2⟩
  · intro a _
    exact Diamond.on_jacobian p a z.val.val

/-- The trace of the diamond group on torsion modulo cusp differences is zero. -/
theorem levelQuotientDiamond_trace (large : 5 ≤ p) (x : levelPrimaryQuotient p) :
    ∑ a : (ZMod p)ˣ, levelQuotientDiamond p a x = 0 := by
  apply PrimaryQuotient.action_trace p _ (rationalAction p) (stable_differences p) _ x
  intro z
  apply (rationalJOne p).subtype_injective
  rw [map_sum,map_zero]
  exact units_trace p large z

/-- Every element of the quotient is annihilated by a power of p. -/
theorem levelPrimaryQuotient_primary (x : levelPrimaryQuotient p) : ∃ k : ℕ, p^k • x = 0 :=
  PrimaryQuotient.killed_by_power p (rationalCuspDifferences p) x

/-- The quotient describes exactly the level-prime part left by Theorem B′. -/
theorem theoremB_iff_levelQuotient_zero (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔ ∀ x : levelPrimaryQuotient p, x=0 :=
  (theoremB_iff_level_primary large).trans (PrimaryQuotient.containment_iff p (rationalCuspDifferences p))

/-- The complete diamond trace of every rational torsion point is represented
by a rational cuspidal divisor. This includes torsion of mixed order. -/
theorem rational_diamond_trace_cuspidal (large : 5 ≤ p) (x : rationalJOne p)
    (torsion : x ∈ AddCommGroup.torsion (rationalJOne p)) :
    ∃ y : rationalJOne p, y ∈ rationalCuspidalClasses p ∧
      y.val = ∑ a : (ZMod p)ˣ, Diamond.pointAction p a • x.val := by
  classical
  let tr : rationalJOne p →+ rationalJOne p := ∑ a : (ZMod p)ˣ, rationalDiamond p a
  have value (z : rationalJOne p) : (tr z).val = ∑ a : (ZMod p)ˣ, Diamond.pointAction p a • z.val := by
    change (rationalJOne p).subtype ((∑ a : (ZMod p)ˣ, rationalDiamond p a) z) = _
    rw [AddMonoidHom.finsetSum_apply,map_sum]
    rfl
  let H := (rationalCuspDifferences p).comap tr
  have inc : AddCommGroup.torsion (rationalJOne p) ≤ H := by
    apply torsion_le_of_primary_le
    intro ℓ prime z mem
    change tr z ∈ rationalCuspDifferences p
    by_cases same : ℓ = p
    · subst ℓ
      have eqn : tr z = 0 := Subtype.ext ((value z).trans (units_trace p large ⟨z,mem⟩))
      rw [eqn]
      exact (rationalCuspDifferences p).zero_mem
    · let : Fact ℓ.Prime := ⟨prime⟩
      have e := prime_primary_rational_cusp_differences_away (ℓ:=ℓ) large same
      have zm : z ∈ AddCommGroup.torsion (rationalJOne p) := by
        obtain ⟨k,hk⟩ := mem
        exact (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ^k,pow_pos prime.pos k,hk⟩)
      have cusp : z ∈ rationalCuspDifferences p := (show z ∈ rationalCuspDifferences p ⊓
        AddCommGroup.primaryComponent (rationalJOne p) ℓ from e ▸ ⟨zm,mem⟩).1
      change (∑ a : (ZMod p)ˣ, rationalDiamond p a) z ∈ _
      rw [AddMonoidHom.finsetSum_apply]
      exact (rationalCuspDifferences p).sum_mem (fun a _ => stable_differences p a cusp)
  exact ⟨tr x,differences_le_rational p (inc torsion),value x⟩

end OggCES.J1.Cuspidal
