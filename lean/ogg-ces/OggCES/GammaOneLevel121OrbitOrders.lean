import OggCES.GammaOneActualAppendixQuotients
import OggCES.GammaOneLevel49ExceptionalPoint

/-! # Orders of the nonrational orbit classes in the level-121 cuspidal quotient -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.Yang

/-- A class vanishes modulo rational cusp differences exactly when its
nonrational orbit coefficients occur in a principal Yang divisor. -/
theorem class_in_differences_iff_projection {N : ℕ} [NeZero N] {ι : Type*}
    (odd : Odd N) (cop : N.Coprime 12) (L : ι → ProperCuspLabel N) (onto : Function.Surjective L)
    (D : invariantPoleDivisors N) :
    invariantClass N D ∈ rationalCuspDifferences N ↔
      cuspOrbitProjection (fun i ↦ (L i).val.cusp) D ∈ (labeledYangOrders odd L).range := by
  refine ⟨projection_mem_of_class_in_differences odd cop L D,?_⟩
  rintro ⟨m,hm⟩
  let B := D - yangDivisor odd m
  let f := cuspOrbitProjection (fun i ↦ (L i).val.cusp)
  have zero : f B = 0 := sub_eq_zero.mpr hm.symm ▸ (show f B = f D - f (yangDivisor odd m) from map_sub f _ _)
  have rational : invariantClass N B ∈ rationalCuspDifferences N := by
    apply class_mem_differences_of_rational_support
    intro v hv
    have nz := Finsupp.mem_support_iff.mp hv
    have pole : v.ord (geometricJ N) < 0 := by
      by_contra! reg
      exact nz (B.property.1 v reg)
    obtain ⟨l,σ,e⟩ := exists_label_conjugate odd ⟨v,pole⟩
    change arithmeticGalois (x1FunctionField N) σ • l.cusp.val = v at e
    by_cases full : l.denominator = N
    · have hl := (label_fixed_iff_denominator (cop.of_dvd_right (by decide : 6 ∣ 12)) l).mpr full
      rw [hl] at e
      rw [← e]
      exact hl
    · obtain ⟨i,eqn⟩ := onto ⟨l,full⟩
      have eqc := congrArg (fun t : ProperCuspLabel N ↦ B.val.val t.val.cusp.val) eqn
      have atLabel : B.val.val l.cusp.val = 0 := eqc.symm.trans (congrFun zero i)
      have fixed := SemilinearAut.divisor_smul_apply_smul (arithmeticGalois (x1FunctionField N) σ) B.val.val l.cusp.val
      rw [B.property.2 σ,e,atLabel] at fixed
      exact (nz fixed).elim
  have principal : invariantClass N (yangDivisor odd m) = 0 :=
    ((yangDivisor_range odd cop).le ⟨m,rfl⟩)
  change invariantClass N (D-yangDivisor odd m) ∈ rationalCuspDifferences N at rational
  rwa [map_sub,principal,sub_zero] at rational

namespace At121

private abbrev lab : Fin 6 → ProperCuspLabel 121 := squareCuspLabel (p:=11) (by decide) (by decide)
private abbrev proj : invariantPoleDivisors 121 →+ (Fin 6 → ℤ) :=
  cuspOrbitProjection (fun i : Fin 6 ↦ (lab i).val.cusp)
private abbrev qclass : invariantPoleDivisors 121 →+ rationalCuspidalQuotient 121 :=
  (QuotientAddGroup.mk' ((rationalCuspDifferences 121).comap (rationalCuspidalClasses 121).subtype)).comp
  (invariantClass 121).rangeRestrict

/-- The orbit sum corrected at infinity, viewed in Cʳᵃᵗ(121)/C∞(121).
Index zero is the Fricke orbit, and indices one through five label the
orbits at denominator eleven. -/
def orbitClass (i : Fin 6) : rationalCuspidalQuotient 121 :=
  qclass (markedCuspOrbit (lab i).val.cusp)

private theorem zero_iff_obstruction (D : invariantPoleDivisors 121) :
    qclass D = 0 ↔ Level121.character (proj D) = 0 := by
  let H := (rationalCuspDifferences 121).comap (rationalCuspidalClasses 121).subtype
  let x : rationalCuspidalClasses 121 := (invariantClass 121).rangeRestrict D
  have coords := class_in_differences_iff_projection (N:=121) (by decide) (by decide) lab
    (squareCuspLabel_bijective (p:=11) (by decide) (by decide)).2 D
  exact (QuotientAddGroup.eq_zero_iff (N:=H) x).trans
    (coords.trans (SetLike.ext_iff.mp orders_range (proj D)))

private theorem projected_mark (i : Fin 6) : proj (markedCuspOrbit (lab i).val.cusp) = Pi.single i 1 := by
  classical
  funext j
  have away : (lab j).val.cusp.val ≠ infinityPlace 121 := by
    intro same
    apply (lab j).property
    apply (label_fixed_iff_denominator (by decide) _).mp
    rw [same]
    exact infinity_fixed _
  change (markedCuspOrbit (lab i).val.cusp).val.val (lab j).val.cusp.val = _
  rw [markedCuspOrbit_order _ _ away]
  by_cases e : j=i
  · subst j
    rw [if_pos (cuspConjugate_refl _),Pi.single_eq_same]
  · rw [if_neg (fun h ↦ e ((squareCuspLabel_bijective (p:=11) (by decide) (by decide)).1
      (Subtype.ext (eq_label_of_conjugate (by decide) (by decide) _ _ h))).symm),Pi.single_eq_of_ne e]

private theorem residue_order (i : Fin 6) : addOrderOf (Level121.character (Pi.single i 1)) =
    if i=0 then 5 else 25 := by
  let weights : Fin 6 → ℕ := ![20,16,6,11,21,1]
  have value : Level121.character (Pi.single i 1) = (weights i : ZMod 25) := by fin_cases i <;> decide
  rw [value,ZMod.addOrderOf_coe _ (by decide)]
  fin_cases i <;> decide

private theorem order_of_same_kernel {A : Type*} {B : Type*} {E : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    (f : A →+ B) (g : A →+ E) (same : ∀ a, f a = 0 ↔ g a = 0) (a : A) :
    addOrderOf (f a) = addOrderOf (g a) := by
  have killed (n : ℕ) : n • f a = 0 ↔ n • g a = 0 := by
    simpa only [map_nsmul] using same (n • a)
  exact Nat.dvd_antisymm
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((killed _).mpr (addOrderOf_nsmul_eq_zero _)))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((killed _).mp (addOrderOf_nsmul_eq_zero _)))

/-- The Fricke orbit has order five in the quotient. Each middle orbit,
corrected at infinity, generates the cyclic quotient of order 25. -/
theorem orbitClass_order (i : Fin 6) : addOrderOf (orbitClass i) = if i=0 then 5 else 25 := by
  let χ : invariantPoleDivisors 121 →+ ZMod 25 := Level121.character.comp proj
  have order := order_of_same_kernel (A:=↥(invariantPoleDivisors 121))
    (B:=rationalCuspidalQuotient 121) (E:=ZMod 25) qclass χ
    (fun D ↦ zero_iff_obstruction D) (markedCuspOrbit (N:=121) (lab i).val.cusp)
  have coords := congrArg Level121.character (projected_mark i)
  exact order.trans ((congrArg addOrderOf coords).trans (residue_order i))

end At121
end OggCES.J1.Cuspidal
