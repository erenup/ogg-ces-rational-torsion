module
public import OggCES.CDTPrincipalSplitting
public import OggCES.CDTPrincipalBoundedField
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PrimitiveElement

/-! The actual bounded weak field and a higher rational principal field are
linearly disjoint over their common rational principal level. The monic minimal
polynomial over the weak field has all its roots in the full congruence tower;
its coefficients therefore descend through the proven intersection theorem. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier Polynomial Function
open scoped Polynomial

theorem principal_minpoly_degree {n m : ℕ} (hn : 0<n) (hm : 0<m) (x : M m) :
    (minpoly (M n) x.val).natDegree ≤ (minpoly (R n) x.val).natDegree := by
  obtain ⟨p,pm,split,ep⟩ := principal_splitting_polynomial hm x
  let y := x.val
  let D := p.map (algebraMap base PuiseuxAmbient)
  let pR := p.map (algebraMap base (R n))
  let Q := minpoly (R n) y
  let U := Q.map (algebraMap (R n) PuiseuxAmbient)
  have Dp : D = (p.map baseToTower).map tower.subtype := by rw [Polynomial.map_map]; rfl
  have DR : pR.map (algebraMap (R n) PuiseuxAmbient) = D := by
    dsimp [pR,D]; rw [Polynomial.map_map]; rfl
  have ev : D.eval y = 0 := by
    rw [Dp]
    change ((p.map baseToTower).map tower.subtype).eval (tower.subtype (rationalPrincipalToTower hm x))=0
    rw [eval_map_apply,ep,map_zero]
  have rp : aeval y pR = 0 := by rw [← eval_map_algebraMap,DR,ev]
  have int : IsIntegral (R n) y := ⟨pR,pm.map _,rp⟩
  have mon : U.Monic := (minpoly.monic int).map _
  have dv : U ∣ D := DR ▸ Polynomial.map_dvd (algebraMap (R n) PuiseuxAmbient) (minpoly.dvd (R n) y rp)
  have Dnz : D≠0 := (pm.map _).ne_zero
  have spl : U.Splits := (Dp ▸ split.map tower.subtype).of_dvd Dnz dv
  have coeffIn : U ∈ Polynomial.lifts tower.subtype := by
    refine spl.mem_lift_of_roots_mem_range mon _ (fun z hz ↦ ?_)
    apply split.mem_range_of_isRoot (pm.map _).ne_zero
    rw [← Dp,← mem_roots Dnz]
    exact Multiset.mem_of_le (Polynomial.roots.le_of_dvd Dnz dv) hz
  have descent : U ∈ Polynomial.lifts (algebraMap (M n) PuiseuxAmbient) := by
    apply (lifts_iff_coeff_lifts U).mpr
    intro i
    obtain ⟨t,et⟩ := (lifts_iff_coeff_lifts U).mp coeffIn i
    have hin : U.coeff i ∈ tower := et ▸ t.property
    have rin : U.coeff i ∈ R n := by simp only [U,coeff_map]; exact (Q.coeff i).property
    exact ⟨⟨_,weak_inter_tower_le hn ⟨rin,hin⟩⟩,rfl⟩
  obtain ⟨F,eF⟩ := (lifts_iff_set_range U).mp descent
  have Fmon : F.Monic := monic_map_iff.mp (eF ▸ mon)
  have root : aeval y F = 0 := by
    rw [← eval_map_algebraMap,eF]
    change (Q.map (algebraMap (R n) PuiseuxAmbient)).eval y = _
    rw [eval_map_algebraMap]
    exact minpoly.aeval _ _
  have deg : F.natDegree = Q.natDegree := by
    have e := congrArg natDegree eF
    simpa [U] using e
  exact deg ▸ natDegree_le_natDegree (minpoly.min (M n) y Fmon root)

def weakOverPrincipal (n : ℕ) : IntermediateField (M n) PuiseuxAmbient :=
  IntermediateField.extendScalars (principal_le_weak n)

def principalOverPrincipal {n k : ℕ} (hn : 0<n) (hk : 0<k) : IntermediateField (M n) PuiseuxAmbient :=
  IntermediateField.extendScalars (M_mono hn (Nat.mul_pos hn hk) (dvd_mul_right _ _))

set_option maxHeartbeats 1200000 in
theorem weak_principal_linearDisjoint {n k : ℕ} (hn : 0<n) (hk : 0<k)
    [FiniteDimensional (M n) (principalOverPrincipal hn hk)] :
    (weakOverPrincipal n).LinearDisjoint (principalOverPrincipal hn hk) := by
  let B := principalOverPrincipal hn hk
  let _ : CharZero PuiseuxAmbient := charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective
  let _ : CharZero (M n) := (M n).val.toRingHom.charZero
  let pb := Field.powerBasisOfFiniteOfSeparable (M n) B
  apply IntermediateField.LinearDisjoint.of_basis_right pb.basis
  let x : M (n*k) := ⟨pb.gen.val,pb.gen.property⟩
  have ge : pb.dim ≤ (minpoly (weakOverPrincipal n) x.val).natDegree := by
    have e := minpoly.algHom_eq B.val B.val.injective pb.gen
    have bound := principal_minpoly_degree hn (Nat.mul_pos hn hk) x
    change (minpoly (M n) (B.val pb.gen)).natDegree ≤ _ at bound
    rw [e,pb.natDegree_minpoly] at bound
    exact bound
  have li := (linearIndependent_pow (K:=weakOverPrincipal n) x.val).comp (Fin.castLEEmb ge) (Fin.castLEEmb ge).injective
  apply Fintype.linearIndependent_iff.mpr
  intro b hb i
  apply (Fintype.linearIndependent_iff.mp li) b _ i
  simp only [Function.comp_apply,pb.basis_eq_pow,map_pow] at hb
  change (∑ i, (b i).val * x.val ^ i.val) = 0 at hb ⊢
  exact hb

end OggCES.CDT.WeakFields
