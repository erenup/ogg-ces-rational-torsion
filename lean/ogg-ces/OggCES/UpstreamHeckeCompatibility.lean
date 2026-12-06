import OggCES.UpstreamHeckeCycles

/-!
# Compatibility of the Hecke operator on rational Jacobian points

Every rational degree-zero class has a rational divisor representative. Computing the operator
on its geometric base change identifies the two endomorphisms on all rational points.
-/

section
noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicCurve AlgebraicGeometry CompactChart CompactWeil CompactHecke FourierGalois
  ModularCurve NormalizedCharts

variable (N : ℕ) [NeZero N] (p : Nat.Primes)
local notation "hn" => NeZero.ne N

/-- On Galois-invariant points the FLT Hecke operator and the compact pull-push operator agree. -/
theorem rational_hecke_compatible (x : rationalJZero N) :
    (jacobianEquiv N (heckeOperatorBar N p x.val)).val =
      classPullback N hn (classOp (Nat.pos_of_ne_zero hn) p.2.ne_zero
        (rationalJacobianEquiv N x).val) := by
  let : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  let y := rationalJacobianEquiv N x
  obtain ⟨d, hd, rep⟩ := y.property
  obtain ⟨D, hD, he⟩ := fixedPoint_of_cycle N d hd
  have eqx : Pic0.mk D = x.val := by
    apply (jacobianEquiv N).injective
    apply Subtype.ext
    rw [he, rep]
    exact congrArg Subtype.val (rationalJacobianEquiv_pull N x)
  obtain ⟨ha, hb, hP, hf, hFI, hNm⟩ := geometricHeckeInputs Constants N p
  let := hP
  rw [← eqx, heckeOperatorBar_apply, heckeOperatorAlong_eq ha hb hFI hf hNm]
  let E := Pic0.degZeroCorrespondence (heckeBetaBar Constants N p.val)
    (heckeAlphaBar Constants N p.val) hb ha hFI D
  calc
    _ = QuotientAddGroup.mk' _ (geometricWeil N (heckeDivBar ha hb D.val)) :=
      jacobianEquiv_mk N E
    _ = _ := ?_
  change QuotientAddGroup.mk' _ (geometricWeil N (heckeDivBar ha hb D.val)) =
    classPullback N hn (classOp _ _ y.val)
  rw [hD, heckeDivBar_baseChange, ← rep]
  exact (classPullback_mk N hn (CompactHecke.onDivisors hn p.2.ne_zero d)).symm

end OggCES.J0.UpstreamModular
