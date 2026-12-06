import OggCES.GammaOneTheoremBResidualCharacters
import OggCES.GammaOneRationalPrimaryReduction

/-! # The good Hecke eigenvalues of potential level-prime obstructions -/

noncomputable section
namespace OggCES.J1.Cuspidal

open ModularCurve
variable (p : ℕ) [Fact p.Prime]

private def rationalHecke (r : Nat.Primes) : rationalJOne p →+ rationalJOne p where
  toFun x := ⟨heckeOperatorOneBar p r x.val,fun σ ↦
    ((JOne.smul_heckeOperatorOneBar_and_smul_diamondOneBar p σ).1 r x.val).trans
      (congrArg (heckeOperatorOneBar p r) (x.property σ))⟩
  map_zero' := Subtype.ext (heckeOperatorOneBar p r).map_zero
  map_add' x y := Subtype.ext ((heckeOperatorOneBar p r).map_add x.val y.val)

/-- The restriction of the geometric Hecke operator to rational p-primary points. -/
def levelPrimaryHecke (r : Nat.Primes) : AddMonoid.End (AddCommGroup.primaryComponent (rationalJOne p) p) :=
  ((rationalHecke p r).comp (AddCommGroup.primaryComponent (rationalJOne p) p).subtype).codRestrict _ fun x ↦ by
    obtain ⟨k,hk⟩ := x.property
    exact ⟨k,((rationalHecke p r).map_nsmul (p^k) x.val).symm.trans
      ((congrArg (rationalHecke p r) hk).trans (rationalHecke p r).map_zero)⟩

/-- The endomorphism induced on the cuspidal quotient at a good prime r. -/
def levelQuotientHecke {r : ℕ} (good : r.Coprime p) : AddMonoid.End (levelPrimaryQuotient p) :=
  levelQuotientDiamond p (ZMod.unitOfCoprime r good) + r • AddMonoidHom.id _

/-- Compatibility with the actual correspondence on geometric divisor classes. -/
theorem levelQuotientHecke_class {r : ℕ} [Fact r.Prime] (good : r.Coprime p)
    (x : AddCommGroup.primaryComponent (rationalJOne p) p) :
    levelQuotientHecke p good (levelPrimaryClass p x) =
      levelPrimaryClass p (levelPrimaryHecke p ⟨r,Fact.out⟩ x) := by
  let q := levelPrimaryClass p
  let y := levelPrimaryHecke p ⟨r,Fact.out⟩ x
  let v := y-r • x
  have different : r ≠ p := fun e ↦ ((Fact.out : r.Prime).coprime_iff_not_dvd.mp good) (dvd_of_eq e)
  have rep : Diamond.pointAction p (ZMod.unitOfCoprime r good) • x.val.val = v.val.val := by
    change _ = heckeOperatorOneBar p ⟨r,Fact.out⟩ x.val.val - r • x.val.val
    rw [GoodReduction.hecke_on_primary_of_ne good (Fact.out : p.Prime) different x.val x.property,add_sub_cancel_right]
  have eqd := levelQuotientDiamond_class p (ZMod.unitOfCoprime r good) x v rep
  change levelQuotientDiamond p (ZMod.unitOfCoprime r good) (q x) + r • q x = q y
  exact (congrArg₂ (fun a b ↦ a+b) eqd (q.map_nsmul r x).symm).trans
    ((q.map_add v (r • x)).symm.trans (congrArg q (sub_add_cancel y (r • x))))

/-- In weight i, every good Tᵣ acts on an order-p class by r + rⁱ mod p
in the direct diamond convention of the manuscript. -/
theorem levelQuotientHecke_weight {r i : ℕ} (good : r.Coprime p) (y : levelPrimaryQuotient p)
    (ord : addOrderOf y = p)
    (weight : ∀ d : (ZMod p)ˣ, levelQuotientDiamond p d y = ((d : ZMod p)^i).val • y) :
    levelQuotientHecke p good y = (((r : ZMod p)+(r : ZMod p)^i).val) • y := by
  have kill : p • y=0 := (congrArg (fun k : ℕ ↦ k • y) ord.symm).trans (addOrderOf_nsmul_eq_zero y)
  change levelQuotientDiamond p (ZMod.unitOfCoprime r good) y + r • y = _
  rw [weight,ZMod.coe_unitOfCoprime,← add_smul]
  let n := ((r : ZMod p)^i).val + r
  have residue : (n : ZMod p) = (r : ZMod p)+(r : ZMod p)^i := by
    simp only [n,Nat.cast_add,ZMod.natCast_zmod_val,add_comm]
  have val : n%p = ((r : ZMod p)+(r : ZMod p)^i).val :=
    (ZMod.val_natCast p n).symm.trans (congrArg ZMod.val residue)
  exact (nsmul_eq_mod_nsmul n kill).trans (congrArg (fun k : ℕ ↦ k • y) val)

/-- The remaining level-prime assertion is equivalent to the absence of
nonzero order-p quotients with the simultaneous good Hecke eigenvalues
r + rⁱ, for the even weights 2 ≤ i ≤ p−3. -/
theorem theoremB_iff_no_residual_hecke_eigensystem (large : 5 ≤ p) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p ↔
      ¬∃ i : ℕ, 0 < i ∧ i < p-1 ∧ Even i ∧
        ∃ y : levelPrimaryQuotient p, y ≠ 0 ∧ addOrderOf y = p ∧
          ∀ (r : ℕ) [Fact r.Prime] (good : r.Coprime p),
            levelQuotientHecke p good y = (((r : ZMod p)+(r : ZMod p)^i).val) • y := by
  constructor
  · rintro h ⟨_,_,_,_,y,non,_,_⟩
    exact non ((theoremB_iff_levelQuotient_zero p large).mp h y)
  · intro noEigen
    apply (theoremB_iff_no_residual_even_weight p large).mpr
    rintro ⟨i,lo,hi,ev,y,non,ord,eigen⟩
    exact noEigen ⟨i,lo,hi,ev,y,non,ord,fun _ _ good ↦ levelQuotientHecke_weight p good y ord eigen⟩

end OggCES.J1.Cuspidal
