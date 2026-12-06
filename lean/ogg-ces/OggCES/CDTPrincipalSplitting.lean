import OggCES.CDTWeakRelativeDegree
import OggCES.FullTowerReciprocity
import Mathlib.Algebra.Polynomial.Lifts

/-! Each rational principal-level modular function satisfies a polynomial over
the rational lambda field which splits completely in the congruence tower.
Cyclotomic reciprocity permutes its full finite modular orbit. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier Polynomial CongruenceSubgroup Function
open scoped Polynomial MatrixGroups

def baseToTower : base →+* tower := Subfield.inclusion
  (fun x hx ↦ by obtain ⟨t,_,e⟩ := (lambda_in_congruence 1 hx).1; exact e ▸ t.property)

private theorem rational_of_arithmetic_fix (y : tower)
    (fix : ∀ σ, towerGalois σ y = y) : y.val ∈ rationalCoefficients := by
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : IsGalois ℚ algebraicConstants := { to_normal := IsAlgClosure.normal _ _ }
  have rat (q : ℚ) : ∃ c : ℚ, (c:ℂ)=y.val.coeff q := by
    have h : towerCoefficient y q ∈ Set.range (algebraMap ℚ algebraicConstants) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) _).mpr fun σ ↦
        (towerGalois_coeff σ y q).symm.trans (congrArg (fun v ↦ towerCoefficient v q) (fix σ))
    obtain ⟨c,ec⟩ := h
    exact ⟨c,congrArg Subtype.val ec⟩
  apply Subfield.mem_iInf.mpr
  intro σ
  apply HahnSeries.ext
  funext q
  change σ (y.val.coeff q) = y.val.coeff q
  obtain ⟨c,ec⟩ := rat q
  rw [← ec]
  exact map_ratCast σ c

private theorem mem_base_of_fixes (y : tower)
    (geo : ∀ g : SL(2,ℤ), modularSlash g y=y) (arith : ∀ σ, towerGalois σ y=y) : y.val ∈ base := by
  have h : y.val ∈ M 1 := by
    rw [M,if_neg (by decide : (1:ℕ)≠0)]
    exact ⟨⟨y,fun g _ ↦ geo g,rfl⟩,rational_of_arithmetic_fix y arith⟩
  rw [M_one,IntermediateField.mem_bot] at h
  obtain ⟨c,ec⟩ := h
  exact ec ▸ c.property

theorem principal_splitting_polynomial {n : ℕ} (hn : 0<n) (x : M n) :
    ∃ p : base[X], p.Monic ∧ (p.map baseToTower).Splits ∧
      (p.map baseToTower).eval (rationalPrincipalToTower hn x) = 0 := by
  classical
  let y := rationalPrincipalToTower hn x
  let a : ℕ+ := ⟨2*n,by positivity⟩
  have incl : (M n).toSubfield ≤ principalAmbient a ⊓ rationalCoefficients := by
    rw [M,if_neg hn.ne']
    exact le_rfl
  have xm := incl x.property
  obtain ⟨v,hv,ev⟩ := xm.1
  have yv : v=y := Subtype.ext ev
  have fixed : y ∈ principalFixed a := yv ▸ hv
  have arith (σ) : towerGalois σ y = y := Subtype.ext (Subfield.mem_iInf.mp xm.2 (complexLift σ).toRingEquiv)
  let s := (modularGroupAction_finite_orbit y).toFinset
  have mem (z : tower) : z ∈ s ↔ ∃ g : SL(2,ℤ), modularSlash g y = z := by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨g,rfl⟩; exact ⟨g⁻¹,rfl⟩
    · rintro ⟨g,rfl⟩; exact ⟨g⁻¹,by simp [modularGroupAction]⟩
  have geo (g : SL(2,ℤ)) (z : tower) (hz : z ∈ s) : modularSlash g z ∈ s := by
    obtain ⟨t,rfl⟩ := (mem z).mp hz
    exact (mem _).mpr ⟨t*g,modularSlash_mul ..⟩
  have gal (σ) (z : tower) (hz : z ∈ s) : towerGalois σ z ∈ s := by
    obtain ⟨t,rfl⟩ := (mem z).mp hz
    obtain ⟨δ,ed⟩ := exists_determinant_lift a.property.ne' (levelDeterminant a σ) t
    exact (mem _).mpr ⟨δ,(arith σ ▸ full_reciprocity_at_level σ ed fixed).symm⟩
  let P : tower[X] := ∏ v ∈ s, (X-C v)
  have invariant (e : tower ≃+* tower) (fw : ∀ v ∈ s, e v ∈ s) (bw : ∀ v ∈ s, e.symm v ∈ s) :
      P.map e.toRingHom = P := by
    simp only [P,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact Finset.prod_bij' (fun v _ ↦ e v) (fun v _ ↦ e.symm v) fw bw
      (fun v _ ↦ e.symm_apply_apply v) (fun v _ ↦ e.apply_symm_apply v) (fun _ _ ↦ rfl)
  have gm (g : SL(2,ℤ)) : P.map (modularSlash g).toRingHom=P :=
    invariant _ (geo g) (geo g⁻¹)
  have am (σ) : P.map (towerGalois σ).toRingHom=P := by
    apply invariant _ (gal σ)
    intro v hv
    change (towerGalois σ)⁻¹ v ∈ s
    rw [← map_inv]
    exact gal σ⁻¹ v hv
  have inbase (i : ℕ) : (P.coeff i).val ∈ base := mem_base_of_fixes _
    (fun g ↦ by simpa only [coeff_map,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe] using congrArg (·.coeff i) (gm g))
    (fun σ ↦ by simpa only [coeff_map,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe] using congrArg (·.coeff i) (am σ))
  have lift : P ∈ Polynomial.lifts baseToTower :=
    (Polynomial.lifts_iff_coeff_lifts P).mpr fun i ↦ ⟨⟨_,inbase i⟩,rfl⟩
  obtain ⟨p,ep⟩ := (Polynomial.lifts_iff_set_range P).mp lift
  have mon : P.Monic := monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)
  refine ⟨p,monic_map_iff.mp (ep ▸ mon),ep ▸ Splits.prod (fun _ _ ↦ Splits.X_sub_C _),?_⟩
  rw [ep]
  simp only [P,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff]
  exact ⟨y,(mem y).mpr ⟨1,modularSlash_one y⟩,sub_self _⟩

end OggCES.CDT.WeakFields
