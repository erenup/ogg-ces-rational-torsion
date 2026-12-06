module
public import OggCES.CDTKummerMonodromy
public import OggCES.CDTNewElementOfIhara

/-! The bounded Fourier subfield with a prescribed common geometric
monodromy kernel, and the new-element argument for a single radical. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence CongruenceSubgroup UpperHalfPlane Filter Function
  ModularForm Ihara
open scoped MatrixGroups Topology Manifold
set_option maxHeartbeats 1800000

def FixedRealization (G : Subgroup SL(2,ℤ)) (x : PuiseuxAmbient) :=
  ∃ f : ℍ → ℂ, FunctionRealizes f x ∧ GermInvariant G f

theorem FixedRealization.constant (G : Subgroup SL(2,ℤ)) (c : ℂ) :
    FixedRealization G (HahnSeries.C c) := ⟨_,.constant c,fun _ _ _ ↦ EventuallyEq.rfl⟩

theorem FixedRealization.binary {G : Subgroup SL(2,ℤ)} {x y : PuiseuxAmbient}
    (hx : FixedRealization G x) (hy : FixedRealization G y)
    (op : ℂ → ℂ → ℂ) (hop : PuiseuxAmbient → PuiseuxAmbient → PuiseuxAmbient)
    (closure : ∀ f g : ℍ → ℂ, FunctionRealizes f x → FunctionRealizes g y →
      FunctionRealizes (fun z ↦ op (f z) (g z)) (hop x y)) : FixedRealization G (hop x y) := by
  obtain ⟨f,rf,fi⟩ := hx
  obtain ⟨g,rg,gi⟩ := hy
  refine ⟨_,closure f g rf rg,?_⟩
  intro s hs z
  filter_upwards [fi s hs z,gi s hs z] with q h₁ h₂
  exact congrArg₂ op h₁ h₂

def fixedRealizationField (G : Subgroup SL(2,ℤ)) : Subfield PuiseuxAmbient where
  carrier := {x | FixedRealization G x}
  zero_mem' := by change FixedRealization G 0; simpa only [map_zero] using FixedRealization.constant G 0
  one_mem' := by change FixedRealization G 1; simpa only [map_one] using FixedRealization.constant G 1
  add_mem' a b := a.binary b (·+·) (·+·) (fun _ _ f g ↦ f.binary g (·+·) (·+·) (·+·)
    (fun h k ↦ h.add k) (fun _ h k ↦ h.add k) (fun _ _ _ ↦ map_add ..))
  mul_mem' a b := a.binary b (·*·) (·*·) (fun _ _ f g ↦ f.binary g (·*·) (·*·) (·*·)
    (fun h k ↦ h.mul k) (fun nq h k ↦ h.mul nq k) (fun _ _ _ ↦ map_mul ..))
  neg_mem' := by
    rintro x ⟨f,rf,fi⟩
    exact ⟨-f,rf.neg,fun s hs z ↦ (fi s hs z).mono fun _ h ↦ congrArg Neg.neg h⟩
  inv_mem' := by
    rintro x ⟨f,rf,fi⟩
    exact ⟨f⁻¹,rf.inv,fun s hs z ↦ (fi s hs z).mono fun _ h ↦ congrArg Inv.inv h⟩

theorem fixedRealizationField_anti {G H : Subgroup SL(2,ℤ)} (le : G ≤ H) :
    fixedRealizationField H ≤ fixedRealizationField G :=
  fun _ ⟨f,rf,stab⟩ ↦ ⟨f,rf,fun s hs ↦ stab s (le hs)⟩

theorem BoundedForm.mem_fixedRealizationField {m : ℕ} (a : BoundedForm m)
    {G : Subgroup SL(2,ℤ)} (le : G ≤ stabilizer a.f) : a.value ∈ fixedRealizationField G :=
  ⟨a.f,a.realizes,fun _ hg _ ↦ Eventually.of_forall fun _ ↦ le hg _⟩

theorem principal_le_fixedRealizationField {n : ℕ} (hn : 0<n) :
    (M n).toSubfield ≤ fixedRealizationField (Gamma (2*n)) := by
  intro x hx
  rw [M,ite_eq_right hn.ne'] at hx
  obtain ⟨y,hy,rfl⟩ := hx.1
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective y
  refine ⟨i.f,.generator i,?_⟩
  intro g hg
  have h : modularSlash g i.value=i.value := hy g hg
  have r : FunctionRealizes (i.slash g).f i.value.val :=
    h ▸ (modularSlash_value g i ▸ FunctionRealizes.generator (i.slash g))
  have e : (i.slash g).f = fun z ↦ i.f (g • z) := by
    funext z
    simp [TowerGenerator.slash_f,SL_slash_apply]
  exact e ▸ r.interiorEqual (.generator i)

namespace PowerKernel
variable {n m ℓ : ℕ}
def fixedField (hn : 0<n) (K : PowerKernel (2*n) ℓ) : IntermediateField base PuiseuxAmbient :=
  R n ⊓ Subfield.extendScalars (show base ≤ fixedRealizationField K.group from
    fun x hx ↦ fixedRealizationField_anti K.principal (principal_le_fixedRealizationField hn
      ((M n).algebraMap_mem (⟨x,hx⟩:base))))

theorem mem_fixedField (hn : 0<n) (K : PowerKernel (2*n) ℓ) (x : PuiseuxAmbient) :
    x∈K.fixedField hn ↔ x∈R n ∧ x∈fixedRealizationField K.group := Iff.rfl

theorem principal_le_fixedField (hn : 0<n) (K : PowerKernel (2*n) ℓ) : M n ≤ K.fixedField hn :=
  fun _ hx ↦ ⟨principal_le_weak _ hx,
    fixedRealizationField_anti K.principal (principal_le_fixedRealizationField hn hx)⟩

theorem fixedField_le_weak (hn : 0<n) (K : PowerKernel (2*n) ℓ) : K.fixedField hn ≤ R n := inf_le_left

theorem fixedField_mono (hn : 0<n) (hm : 0<m) (K : PowerKernel (2*n) ℓ)
    (D : PowerKernel (2*m) ℓ) (dvd : n∣m) (le : D.group ≤ K.group) :
    K.fixedField hn ≤ D.fixedField hm := fun _ hx ↦
  ⟨R_mono hn hm dvd hx.1,fixedRealizationField_anti le hx.2⟩

/-- The edge-lifting assertion for the chosen principal quotient. -/
def EdgeLift (K : PowerKernel n ℓ) (p : ℕ) :=
  ∀ t : Gamma n, ∃ e : edge n p, e.val.1.val ∈ K.group ⊓ Gamma (n*p) ∧ e.val.2.val⁻¹*t.val ∈ K.group

theorem edgeLift_of_joint {p : ℕ} (K : PowerKernel n ℓ) (cop : n.Coprime p)
    (surj : Surjective (jointEdgeMap (p:=p) (QuotientGroup.mk' (K.group.subgroupOf (Gamma n))))) :
    K.EdgeLift p := by
  intro t
  let f := QuotientGroup.mk' (K.group.subgroupOf (Gamma n))
  obtain ⟨e,he⟩ := surj (1,f t,1)
  have l : f e.val.1=1 := congrArg Prod.fst he
  have r : f e.val.2=f t := congrArg (fun v ↦ v.2.1) he
  have red := congrArg (fun v ↦ v.2.2.val) he
  have ep : e.val.1.val ∈ Gamma p := Gamma_mem'.mpr red
  have el : e.val.1 ∈ K.group.subgroupOf (Gamma n) := (QuotientGroup.eq_one_iff e.val.1).mp l
  have er : e.val.2⁻¹*t ∈ K.group.subgroupOf (Gamma n) := QuotientGroup.eq.mp r
  refine ⟨e,⟨el,?_⟩,er⟩
  rw [← principal_inf_coprime cop]
  exact ⟨e.val.1.property,ep⟩

theorem new_dilate {p m : ℕ} (hn : 0<n) (hp : 0<p) (K : PowerKernel (2*n) ℓ)
    (a : BoundedForm m) (exc : a.f ∉ congruence 0) (fix : K.group ≤ stabilizer a.f)
    (indep : K.EdgeLift p) : (a.dilate hp).value ∉ K.fixedField hn ⊔ M (n*p) := by
  let G := K.group ⊓ Gamma (2*(n*p))
  have all : (K.fixedField hn ⊔ M (n*p)).toSubfield ≤ fixedRealizationField G := by
    rw [IntermediateField.sup_toSubfield]
    exact sup_le (fun _ hx ↦ fixedRealizationField_anti inf_le_left hx.2)
      ((principal_le_fixedRealizationField (Nat.mul_pos hn hp)).trans (fixedRealizationField_anti inf_le_right))
  intro mem
  obtain ⟨f,rf,inv⟩ := all mem
  have bg : G ≤ stabilizer (a.dilate hp).f :=
    stabilizer_of_germInvariant (a.dilate hp).realizes rf (a.dilate hp).modular.1 inv
  apply exc
  refine ⟨2*n,by positivity,fun s hs ↦ ?_⟩
  obtain ⟨e,⟨first,level⟩,corr⟩ := indep ⟨s,hs⟩
  have bfix : e.val.1.val ∈ stabilizer (a.f ∘ dilatePoint p hp) :=
    bg ⟨first,(Nat.mul_assoc 2 n p ▸ level)⟩
  have afix := (fixed_dilate_iff a.f hp e.property).mp bfix
  have total : s ∈ stabilizer a.f := by
    simpa only [mul_inv_cancel_left] using (stabilizer a.f).mul_mem afix (fix corr)
  funext z
  simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using total z

end PowerKernel

namespace KummerKernel
variable {m n ℓ p : ℕ}

abbrev fixedField (hn : 0<n) (K : KummerKernel (2*n) ℓ) := K.toPowerKernel.fixedField hn

theorem mem_fixedField (hn : 0<n) (K : KummerKernel (2*n) ℓ) (x : PuiseuxAmbient) :
    x∈K.fixedField hn ↔ x∈R n ∧ x∈fixedRealizationField K.group := Iff.rfl

theorem principal_le_fixedField (hn : 0<n) (K : KummerKernel (2*n) ℓ) : M n ≤ K.fixedField hn :=
  K.toPowerKernel.principal_le_fixedField hn

theorem fixedField_le_weak (hn : 0<n) (K : KummerKernel (2*n) ℓ) : K.fixedField hn ≤ R n := inf_le_left

theorem fixedField_mono (hn : 0<n) (hm : 0<m) (K : KummerKernel (2*n) ℓ)
    (D : KummerKernel (2*m) ℓ) (dvd : n∣m) (le : D.group ≤ K.group) :
    K.fixedField hn ≤ D.fixedField hm := K.toPowerKernel.fixedField_mono hn hm D.toPowerKernel dvd le

abbrev EdgeLift (K : KummerKernel n ℓ) (p : ℕ) := K.toPowerKernel.EdgeLift p

theorem edgeLift_of_joint {p : ℕ} (K : KummerKernel n ℓ) (cop : n.Coprime p)
    (surj : Surjective (jointEdgeMap (p:=p) (QuotientGroup.mk' (K.group.subgroupOf (Gamma n))))) :
    K.EdgeLift p := K.toPowerKernel.edgeLift_of_joint cop surj

theorem new_dilate {p m : ℕ} (hn : 0<n) (hp : 0<p) (K : KummerKernel (2*n) ℓ)
    (a : BoundedForm m) (exc : a.f ∉ congruence 0) (fix : K.group ≤ stabilizer a.f)
    (indep : K.EdgeLift p) : (a.dilate hp).value ∉ K.fixedField hn ⊔ M (n*p) :=
  K.toPowerKernel.new_dilate hn hp a exc fix indep

end KummerKernel
end OggCES.CDT.WeakFields
