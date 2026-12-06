module
public import OggCES.CDTWeakFunctionRealization

/-! The Fourier compositum has a concrete finite-index common stabilizer.
Only finitely many factors in an expression are used, so no finiteness of the
weak modular field or prior equality with a congruence field is required. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence CongruenceSubgroup UpperHalfPlane Filter Function
  ModularForm CDTLambdaCoordinate
open scoped MatrixGroups Topology Manifold
set_option maxHeartbeats 1800000

structure WidthKernel (n : ℕ) where
  group : Subgroup SL(2,ℤ)
  normal : group.Normal
  finite : group.FiniteIndex
  width : cuspWidth group ∣ n

namespace WidthKernel
def ofGroup {n : ℕ} (H : Subgroup SL(2,ℤ)) [H.FiniteIndex] (hw : cuspWidth H ∣ n) : WidthKernel n where
  group := H.normalCore
  normal := inferInstance
  finite := inferInstance
  width := (width_dvd_iff _ _).mpr fun g k ↦ by
    simpa only [mul_inv_rev,mul_assoc] using (width_dvd_iff _ _).mp hw (k*g)

def whole (n : ℕ) : WidthKernel n where
  group := ⊤
  normal := inferInstance
  finite := inferInstance
  width := (width_dvd_iff _ _).mpr (fun _ ↦ trivial)

def intersection {n : ℕ} (a b : WidthKernel n) : WidthKernel n where
  group := a.group ⊓ b.group
  normal := by have _ := a.normal; have _ := b.normal; infer_instance
  finite := by have _ := a.finite; have _ := b.finite; infer_instance
  width := by rw [width_inf]; exact Nat.lcm_dvd a.width b.width

def principal {n : ℕ} (hn : 0<n) : WidthKernel n where
  group := Gamma n
  normal := Gamma_normal n
  finite := by let _ : NeZero n := ⟨hn.ne'⟩; infer_instance
  width := by rw [width_principal]
end WidthKernel

def LocalExpression (n m : ℕ) (x : PuiseuxAmbient) : Prop := ∃ (K : WidthKernel n) (f : ℍ → ℂ),
  FunctionRealizes f x ∧ GermInvariant (K.group ⊓ Gamma m) f

theorem LocalExpression.constant (n m : ℕ) (c : ℂ) : LocalExpression n m (HahnSeries.C c) :=
  ⟨.whole n,fun _ ↦ c,.constant c,fun _ _ _ ↦ EventuallyEq.rfl⟩

theorem LocalExpression.binary {n m : ℕ} {x y : PuiseuxAmbient}
    (hx : LocalExpression n m x) (hy : LocalExpression n m y)
    (op : ℂ → ℂ → ℂ) (hop : PuiseuxAmbient → PuiseuxAmbient → PuiseuxAmbient)
    (closure : ∀ f g : ℍ → ℂ, FunctionRealizes f x → FunctionRealizes g y →
      FunctionRealizes (fun z ↦ op (f z) (g z)) (hop x y)) : LocalExpression n m (hop x y) := by
  obtain ⟨K,f,rf,fi⟩ := hx
  obtain ⟨L,g,rg,gi⟩ := hy
  refine ⟨K.intersection L,_,closure f g rf rg,?_⟩
  intro s hs z
  filter_upwards [fi s ⟨hs.1.1,hs.2⟩ z,gi s ⟨hs.1.2,hs.2⟩ z] with q h₁ h₂
  exact congrArg₂ op h₁ h₂

def expressionField (n m : ℕ) : Subfield PuiseuxAmbient where
  carrier := {x | LocalExpression n m x}
  zero_mem' := by change LocalExpression n m 0; simpa only [map_zero] using LocalExpression.constant n m 0
  one_mem' := by change LocalExpression n m 1; simpa only [map_one] using LocalExpression.constant n m 1
  add_mem' a b := a.binary b (·+·) (·+·) (fun _ _ f g ↦ f.binary g (·+·) (·+·) (·+·)
    (fun h k ↦ h.add k) (fun _ h k ↦ h.add k) (fun _ _ _ ↦ map_add ..))
  mul_mem' a b := a.binary b (·*·) (·*·) (fun _ _ f g ↦ f.binary g (·*·) (·*·) (·*·)
    (fun h k ↦ h.mul k) (fun nq h k ↦ h.mul nq k) (fun _ _ _ ↦ map_mul ..))
  neg_mem' := by
    rintro x ⟨K,f,rf,fi⟩
    exact ⟨K,-f,rf.neg,fun s hs z ↦ (fi s hs z).mono fun _ h ↦ congrArg Neg.neg h⟩
  inv_mem' := by
    rintro x ⟨K,f,rf,fi⟩
    exact ⟨K,f⁻¹,rf.inv,fun s hs z ↦ (fi s hs z).mono fun _ h ↦ congrArg Inv.inv h⟩

theorem boundedForm_expression {n : ℕ} (m : ℕ) (a : BoundedForm n) : a.value ∈ expressionField n m := by
  have _ := a.finite
  let K := WidthKernel.ofGroup a.group a.width
  exact ⟨K,a.f,a.realizes,fun s hs z ↦ Eventually.of_forall fun q ↦
    a.stabilizer_includes (a.group.normalCore_le hs.1) _⟩

theorem principal_expression (n : ℕ) {m : ℕ} (hm : 0<m) : (M m).toSubfield ≤ expressionField n (2*m) := by
  intro x hx
  rw [M,ite_eq_right hm.ne'] at hx
  obtain ⟨y,hy,rfl⟩ := hx.1
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective y
  refine ⟨.whole n,i.f,.generator i,?_⟩
  intro g hg
  have h : modularSlash g i.value=i.value := hy g hg.2
  have r : FunctionRealizes (i.slash g).f i.value.val := h ▸ (modularSlash_value g i ▸ FunctionRealizes.generator (i.slash g))
  have e : (i.slash g).f = fun z ↦ i.f (g • z) := by funext z; simp [TowerGenerator.slash_f,SL_slash_apply]
  exact e ▸ r.interiorEqual (.generator i)

theorem compositum_expression {N k : ℕ} (hn : 0<N) (hk : 0<k) :
    (R N ⊔ M (N*k)).toSubfield ≤ expressionField (2*N) (2*(N*k)) := by
  rw [IntermediateField.sup_toSubfield]
  apply sup_le _ (principal_expression (2*N) (Nat.mul_pos hn hk))
  let E := expressionField (2*N) (2*(N*k))
  have pc : (M (N*k)).toSubfield ≤ E := principal_expression (2*N) (Nat.mul_pos hn hk)
  have inc : base ≤ E := by
    intro x hx
    apply pc
    exact (M (N*k)).algebraMap_mem (⟨x,hx⟩ : base)
  let Z := Subfield.extendScalars inc
  suffices h : R N ≤ Z from h
  rw [R,ite_eq_right hn.ne',IntermediateField.adjoin_le_iff]
  rintro x ⟨Γ,fi,wid,w,wp,f,mod,h,d,b,A,div,sums,rfl⟩
  let a : BoundedForm (2*N) := ⟨Γ,fi,wid,w,wp,f,mod,h,d,b,A,div,sums⟩
  change a.value ∈ E
  exact boundedForm_expression (2*(N*k)) a

theorem common_kernel_of_dilate {N p : ℕ} (hn : 0<N) (hp : 0<p) (a : BoundedForm (2*N))
    (mem : (a.dilate hp).value ∈ R N ⊔ M (N*p)) :
    ∃ G : Subgroup SL(2,ℤ), G.Normal ∧ G.FiniteIndex ∧ G ≤ Gamma (2*N) ∧
      cuspWidth G ∣ 2*N ∧ G ≤ stabilizer a.f ∧
      G ⊓ Gamma (2*(N*p)) ≤ stabilizer (a.f ∘ dilatePoint p hp) := by
  obtain ⟨K,g,rg,inv⟩ := compositum_expression hn hp mem
  let b := a.dilate hp
  have bg : K.group ⊓ Gamma (2*(N*p)) ≤ stabilizer b.f :=
    stabilizer_of_germInvariant b.realizes rg b.modular.1 inv
  have _ := a.finite
  let L := WidthKernel.ofGroup a.group a.width
  let P := WidthKernel.principal (Nat.mul_pos (by decide : 0<2) hn)
  let D := (K.intersection L).intersection P
  exact ⟨D.group,D.normal,D.finite,(fun _ h ↦ h.2),D.width,fun _ h ↦ a.stabilizer_includes (a.group.normalCore_le h.1.2),
    fun _ h ↦ bg ⟨h.1.1.1,h.2⟩⟩

end OggCES.CDT.WeakFields
