module

public import OggCES.ComplexFourierGerms
public import OggCES.AffineHecke
public import OggCES.GoodHeckeCosets
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! The full coset orbit computes the degree of the modular equation. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.ModularEquation

open Function Polynomial UpperHalfPlane PlaneNormalization
open scoped MatrixGroups Polynomial

variable {N : ℕ} [NeZero N] (hn : 0 < N)

local instance : Fintype (GammaZeroCosets N) := Subgroup.fintypeQuotientOfFiniteIndex

theorem degree_lower (P : ℂ[X][X]) (mon : P.Monic)
    (zero : ∀ z, evaluateOnGammaZero hn P z = 0) :
    Nat.card (GammaZeroCosets N) ≤ P.natDegree := by
  classical
  obtain ⟨z,sep⟩ := exists_analyticJBranch_separating_point N hn
  let Q := P.map (evalRingHom (analyticJ z))
  have roots (a : GammaZeroCosets N) : Q.eval (analyticJBranch hn a z) = 0 := by
    simpa only [Q,analyticJBranch,evaluateOnGammaZero,analyticJ_invariant] using zero (a.out⁻¹ • z)
  by_contra! lt
  have small : Q.natDegree < Fintype.card (GammaZeroCosets N) := by
    simpa only [Q,mon.natDegree_map,Nat.card_eq_fintype_card] using lt
  exact (mon.map _).ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q sep roots small)

theorem degree_of_orbit (P : ℂ[X][X]) (mon : P.Monic)
    (orbit : ∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
      ∏ a : GammaZeroCosets N, (X - C (analyticJBranch hn a z))) :
    P.natDegree = Nat.card (GammaZeroCosets N) := by
  classical
  have e := congrArg natDegree (orbit (⟨Complex.I,by simp⟩ : ℍ))
  simpa only [mon.natDegree_map,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,
    Nat.card_eq_fintype_card] using e

theorem orbit_vanishes (P : ℂ[X][X])
    (orbit : ∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
      ∏ a : GammaZeroCosets N, (X - C (analyticJBranch hn a z))) (z : ℍ) :
    evaluateOnGammaZero hn P z = 0 := by
  classical
  change Polynomial.eval (analyticJ (dilatePoint N hn z)) _ = 0
  rw [orbit,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2,ℤ)) : GammaZeroCosets N))
  simp [analyticJBranch_mk]

attribute [local instance] PlaneNormalization.polynomialOnPlane PlaneNormalization.planeTower FourierBaseChange.planeAlgebra GlobalTate.polyAlg

/-- The canonical minimal polynomial specializes, at every point of the
upper half-plane, to the complete product over the distinct branch functions. -/
theorem complex_minpoly_orbit :
    ∀ z : ℍ, (minpoly ℂ[X] (second ℂ N hn.ne')).map (evalRingHom (analyticJ z)) =
      ∏ a : GammaZeroCosets N, (X - C (analyticJBranch hn a z)) := by
  classical
  let y := second ℂ N hn.ne'
  have iy := second_integral ℂ N hn.ne'
  let P := minpoly ℂ[X] y
  have mon : P.Monic := minpoly.monic iy
  have compat (Q : ℂ[X][X]) : evaluateOnGammaZero hn Q = 0 ↔ aeval y Q = 0 := by
    exact (ComplexFourier.preserves_relations hn Q).symm
  have lower : Nat.card (GammaZeroCosets N) ≤ P.natDegree :=
    degree_lower hn P mon (congrFun ((compat P).mpr (minpoly.aeval ℂ[X] y)))
  obtain ⟨Q,mQ,orb⟩ := exists_analyticModularPolynomial N
  have zero : aeval y Q = 0 := (compat Q).mp (funext (orbit_vanishes hn Q orb))
  let A := FourierBaseChange.plane ℂ N hn.ne'
  let K := GlobalTate.field ℂ N hn.ne'
  let : Module.IsTorsionFree ℂ[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    intro a b e
    have eq := congrArg (algebraMap A K) e
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply] at eq
    exact ((GlobalTate.rationalBase ℂ N hn.ne').injective.comp
      (IsFractionRing.injective ℂ[X] (RatFunc ℂ))) eq)
  have dvd : P ∣ Q := minpoly.isIntegrallyClosed_dvd iy zero
  have eq := eq_of_monic_of_dvd_of_natDegree_le mon mQ dvd ((degree_of_orbit hn Q mQ orb).le.trans lower)
  rw [← show Q = minpoly ℂ[X] (second ℂ N hn.ne') from eq]
  exact orb

theorem complex_minpoly_degree :
    (minpoly ℂ[X] (second ℂ N hn.ne')).natDegree = Nat.card (GammaZeroCosets N) :=
  degree_of_orbit hn _ (minpoly.monic (second_integral ℂ N hn.ne')) (complex_minpoly_orbit hn)

open LaurentDescent

private theorem rat_complex (x y : LaurentSeries ℚ) (P : ℚ[X][X]) :
    complexify (eval₂vars x y P) =
      eval₂vars (complexify x) (complexify y) (P.map (mapRingHom (Rat.castHom ℂ))) := by
  change complexify (P.eval₂ _ _) = (P.map _).eval₂ _ _
  rw [hom_eval₂,eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
  simp only [RingHom.comp_apply,coe_mapRingHom,map_X,coe_eval₂RingHom,eval₂_X]

omit [NeZero N] in
private theorem plane_zero_iff {F : Type*} [Field F] [CharZero F] (P : F[X][X]) :
    aeval (second F N hn.ne') P = 0 ↔ eval₂vars (GlobalTate.j F) (GlobalTate.jN F N hn.ne') P = 0 := by
  let A := FourierBaseChange.plane F N hn.ne'
  have e : A.val.toRingHom (aeval (second F N hn.ne') P) =
      eval₂vars (GlobalTate.j F) (GlobalTate.jN F N hn.ne') P := by
    change A.val.toRingHom (P.eval₂ (algebraMap F[X] A) _) = _
    rw [hom_eval₂]
    change P.eval₂ _ _ = P.eval₂ _ _
    congr 1
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change (A.val (aeval (first F N hn.ne') (C c))) = _
      rw [aeval_C,A.val.commutes,LaurentSeries.algebraMap_apply]
      simp
    · change A.val (aeval (first F N hn.ne') X) = _
      rw [aeval_X]
      simp
  rw [← e]
  exact ⟨fun z ↦ by rw [z,map_zero], fun z ↦ Subtype.ext z⟩

/-- Projection from the complex polynomial preserves the monic leading term;
conversely extension of coefficients preserves every rational Fourier relation. -/
theorem rational_minpoly_degree :
    (minpoly ℚ[X] (second ℚ N hn.ne')).natDegree = Nat.card (GammaZeroCosets N) := by
  classical
  let y := second ℚ N hn.ne'
  let P := minpoly ℚ[X] y
  have iy := second_integral ℚ N hn.ne'
  have mon : P.Monic := minpoly.monic iy
  have lower : Nat.card (GammaZeroCosets N) ≤ P.natDegree := by
    have rel := (plane_zero_iff hn P).mp (minpoly.aeval ℚ[X] y)
    have ce := congrArg complexify rel
    rw [map_zero,rat_complex,JFourier.complexify_asLaurent,JFourier.complexify_asLaurent] at ce
    let PC := P.map (mapRingHom (Rat.castHom ℂ))
    have e : ComplexFourier.polynomial hn PC = 0 := Subtype.ext ((ComplexFourier.polynomial_val hn PC).trans ce)
    have v := congrFun ((ComplexFourier.preserves_relations hn PC).mp e)
    simpa only [PC,mon.natDegree_map] using degree_lower hn PC (mon.map _) v
  obtain ⟨Q,mQ,orb⟩ := exists_analyticModularPolynomial N
  have van := LaurentEvaluation.eval₂vars_eq_zero hn Q (orbit_vanishes hn Q orb)
  have ce : eval₂vars (complexify (GlobalTate.j ℚ)) (complexify (GlobalTate.jN ℚ N hn.ne')) Q = 0 := by
    simpa only [JFourier.complexify_asLaurent] using van
  obtain ⟨R,mR,deg,rel⟩ := JFourier.monic_relation_descent _ _ Q mQ ce
  have up := Polynomial.natDegree_le_natDegree (minpoly.min ℚ[X] y mR ((plane_zero_iff hn R).mpr rel))
  exact le_antisymm (up.trans (deg.trans (degree_of_orbit hn Q mQ orb)).le) lower

attribute [local instance] GlobalTate.ratAlg GlobalTate.scalarTower GlobalTate.finiteField

local instance {L : Type*} [Field L] [CharZero L] : CharZero (LaurentSeries L) :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : L →+* LaurentSeries L)) HahnSeries.C_injective

open IntermediateField GlobalTate
open scoped IntermediateField

omit [NeZero N] in
theorem field_degree_minpoly (L : Type*) [Field L] [CharZero L] :
    Module.finrank (RatFunc L) (field L N hn.ne') = (minpoly L[X] (second L N hn.ne')).natDegree := by
  let E := L⟮j L⟯
  let T := towerField L N hn.ne'
  let S := field L N hn.ne'
  let ψ : E ≃+* RatFunc L := (coord L).symm.toRingEquiv
  let θ : T ≃+* S := twoGeneratorsEquiv L N hn.ne'
  have square : (algebraMap (RatFunc L) S).comp ψ.toRingHom =
      θ.toRingHom.comp (algebraMap E T) := by
    apply RingHom.ext
    intro t
    change twoGeneratorsEquiv L N hn.ne' (algebraMap E T (coord L ((coord L).symm t))) = _
    rw [(coord L).apply_symm_apply]
    rfl
  have iy : IsIntegral E (jN L N hn.ne') := by
    obtain ⟨Q,mon,rel⟩ := JFourier.modular_equation_over N hn.ne'
    let ev : ℚ[X] →+* E := eval₂RingHom (Rat.castHom E) (AdjoinSimple.gen L (j L))
    refine ⟨Q.map ev,mon.map ev,?_⟩
    rw [eval₂_map]
    change Q.eval₂ ((algebraMap E (LaurentSeries L)).comp ev) _ = 0
    suffices (algebraMap E (LaurentSeries L)).comp ev =
        eval₂RingHom (Rat.castHom _) (j L) by rw [this]; exact rel L
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp [ev,AdjoinSimple.coe_gen]
  let : FiniteDimensional E T := IntermediateField.adjoin.finiteDimensional iy
  let : Algebra.IsIntegral E T := Algebra.IsIntegral.of_finite E T
  let g : T := AdjoinSimple.gen E (jN L N hn.ne')
  let y := second L N hn.ne'
  let A := FourierBaseChange.plane L N hn.ne'
  have transport := minpoly.map_eq_of_equiv_equiv (R := E) (S := T) (f := ψ) (g := θ) square g
  have same : minpoly E (jN L N hn.ne') = minpoly E g :=
    minpoly.algebraMap_eq (algebraMap T (LaurentSeries L)).injective g
  have integral := second_integral L N hn.ne'
  have fractions := minpoly.isIntegrallyClosed_eq_field_fractions (RatFunc L) S integral
  have e : θ g = algebraMap A S y := rfl
  rw [e,fractions] at transport
  have d := congrArg natDegree transport
  rw [(minpoly.monic (Algebra.IsIntegral.isIntegral (R := E) g)).natDegree_map,
    (minpoly.monic integral).natDegree_map] at d
  rw [← Algebra.finrank_eq_of_equiv_equiv ψ θ square,IntermediateField.adjoin.finrank iy,same,d]


/-- Absolute degree of the actual rational Fourier field over the j-line. -/
theorem rational_field_degree :
    Module.finrank (RatFunc ℚ) (field ℚ N hn.ne') = Nat.card (GammaZeroCosets N) :=
  (field_degree_minpoly hn ℚ).trans (rational_minpoly_degree hn)

/-- The extension that defines the forgetful norm at a good prime has
exactly r+1 embeddings. -/
theorem relative_field_degree {r : ℕ} [Fact r.Prime] (cop : r.Coprime N) :
    let hb := Nat.mul_ne_zero (Fact.out : r.Prime).ne_zero hn.ne'
    letI := (Forgetful.inclusion hn.ne' hb (dvd_mul_left N r)).toAlgebra
    Module.finrank (field ℚ N hn.ne') (field ℚ (r*N) hb) = r+1 := by
  let hp := (Fact.out : r.Prime).pos
  let hb := Nat.mul_ne_zero hp.ne' hn.ne'
  let : NeZero (r*N) := ⟨hb⟩
  let A := field ℚ N hn.ne'
  let B := field ℚ (r*N) hb
  let := (Forgetful.inclusion hn.ne' hb (dvd_mul_left N r)).toAlgebra
  let : IsScalarTower (RatFunc ℚ) A B := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦
    (Forgetful.rational_compat hn.ne' hb (dvd_mul_left N r) x).symm)
  have d := Module.finrank_mul_finrank (RatFunc ℚ) A B
  rw [rational_field_degree hn,rational_field_degree (Nat.mul_pos hp hn)] at d
  have incl : CongruenceSubgroup.Gamma0 (r*N) ≤ CongruenceSubgroup.Gamma0 N := fun g hg ↦
    GoodHecke.lower_iff.mpr ((show (N : ℤ) ∣ (r*N : ℕ) by exact_mod_cast dvd_mul_left N r).trans
      (GoodHecke.lower_iff.mp hg))
  have ind := Subgroup.relIndex_mul_index incl
  rw [GoodHecke.relative_index cop,mul_comm] at ind
  exact Nat.eq_of_mul_eq_mul_left (CongruenceSubgroup.Gamma0 N).index_pos (d.trans ind.symm)

end OggCES.J0.ModularEquation
