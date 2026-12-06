module
public import OggCES.CDTCompositumStabilizer

/-! The geometric new element of CDT §4.3 from the strengthened Ihara
surjectivity on the actual finite monodromy quotient and the congruence
reduction of the first edge vertex. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence CongruenceSubgroup UpperHalfPlane ModularForm
  Function Ihara
open scoped MatrixGroups Topology

/-- Lifting the second vertex modulo G while the first lies both in G and
in the extra principal level. This is the consequence of CDT Lemma 4.4.4
needed for arbitrary rational functions in the compositum. -/
def EdgeIndependence (n p : ℕ) : Prop :=
  ∀ G : Subgroup SL(2,ℤ), G.Normal → G.FiniteIndex → G ≤ Gamma n → cuspWidth G ∣ n →
    ∀ t : Gamma n, ∃ e : edge n p, e.val.1.val ∈ G ⊓ Gamma (n*p) ∧ e.val.2.val⁻¹*t.val ∈ G

def edgeReduction (n p : ℕ) := (reduceSL p).comp ((Gamma n).subtype.comp (vertexMap (N:=n) (p:=p) false))

def jointEdgeMap {n p : ℕ} {Q : Type*} [Group Q] (f : Gamma n →* Q) :=
  ((f.comp (vertexMap (N:=n) (p:=p) false)).prod ((f.comp (vertexMap (N:=n) (p:=p) true)).prod
    (edgeReduction n p).rangeRestrict))

theorem edgeIndependence_of_joint_surjective {n p : ℕ} (cop : n.Coprime p)
    (surj : ∀ (G : Subgroup SL(2,ℤ)) [G.Normal] [G.FiniteIndex], G ≤ Gamma n → cuspWidth G ∣ n →
      Surjective (jointEdgeMap (p:=p) (QuotientGroup.mk' (G.subgroupOf (Gamma n))))) : EdgeIndependence n p := by
  intro G normal finite le wid t
  let f := QuotientGroup.mk' (G.subgroupOf (Gamma n))
  obtain ⟨e,he⟩ := surj G le wid (1,f t,1)
  have l : f e.val.1=1 := congrArg Prod.fst he
  have r : f e.val.2=f t := congrArg (fun v ↦ v.2.1) he
  have red := congrArg (fun v ↦ v.2.2.val) he
  have ep : e.val.1.val ∈ Gamma p := Gamma_mem'.mpr red
  have el : e.val.1 ∈ G.subgroupOf (Gamma n) := (QuotientGroup.eq_one_iff e.val.1).mp l
  have er : e.val.2⁻¹*t ∈ G.subgroupOf (Gamma n) := QuotientGroup.eq.mp r
  refine ⟨e,⟨el,?_⟩,er⟩
  rw [← principal_inf_coprime cop]
  exact ⟨e.val.1.property,ep⟩

theorem new_dilate_of_independence {N p : ℕ} (hn : 0<N) (hp : 0<p)
    (indep : EdgeIndependence (2*N) p) (a : BoundedForm (2*N)) (outside : a.value ∉ M N) :
    (a.dilate hp).value ∉ R N ⊔ M (N*p) := by
  intro mem
  obtain ⟨G,gn,gf,le,wid,ag,bg⟩ := common_kernel_of_dilate hn hp a mem
  apply a.noncongruence_of_exception hn outside
  refine ⟨2*N,by positivity,fun t ht ↦ ?_⟩
  obtain ⟨e,⟨first,kernel⟩,corr⟩ := indep G gn gf le wid ⟨t,ht⟩
  have bfix : e.val.1.val ∈ stabilizer (a.f ∘ dilatePoint p hp) :=
    bg ⟨first,(Nat.mul_assoc 2 N p ▸ kernel)⟩
  have afix := (fixed_dilate_iff a.f hp e.property).mp bfix
  have total : t ∈ stabilizer a.f := by
    have h := (stabilizer a.f).mul_mem afix (ag corr)
    simpa only [mul_inv_cancel_left] using h
  funext z
  simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using total z

theorem integerCDT_of_disks_and_ihara
    (disks : ∀ n : ℕ, 2 ≤ n → ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 1) ∧ F 0 = 0 ∧
      (∀ z ∈ Metric.ball 0 1, deriv F z ≠ 0) ∧ Schwarz.scale n ≤ ‖deriv F 0‖ ∧
      ∀ z ∈ Metric.ball 0 1, F z^n ≠ 1)
    (ihara : ∀ n p : ℕ, 0<n → p.Prime → ¬p ∣ 2*n → EdgeIndependence (2*n) p) : IntegerCDT := by
  apply integerCDT_of_disks_and_new_element disks
  intro n p hn hp good exc
  obtain ⟨a,outside⟩ := BoundedForm.exists_exceptional hn exc
  exact ⟨(a.dilate hp.pos).value,BoundedForm.dilate_mem_weak hn hp.pos a,
    new_dilate_of_independence hn hp.pos (ihara n p hn hp good) a outside⟩

end OggCES.CDT.WeakFields
