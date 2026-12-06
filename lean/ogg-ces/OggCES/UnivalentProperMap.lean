import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

/-! Propagation of one-point fibers of a proper open map across the
connected ordinary locus of a branched curve map. -/

section
namespace OggCES.J0
open Set Function Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] (f : X → Y)

def simpleFibers : Set Y := {y | ∀ a b : X, f a=y → f b=y → a=b}

theorem simpleFibers_closed (op : IsOpenMap f) : IsClosed (simpleFibers f) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  change ¬∀ a b : X, f a=y → f b=y → a=b at hy
  push Not at hy
  obtain ⟨a,b,ay,by',ab⟩ := hy
  obtain ⟨U,V,u,v,au,bv,dis⟩ := t2_separation ab
  apply Filter.mem_of_superset (Filter.inter_mem ((op U u).mem_nhds ⟨a,au,ay⟩) ((op V v).mem_nhds ⟨b,bv,by'⟩))
  rintro t ⟨⟨a,au,at'⟩,⟨b,bv,bt⟩⟩ h
  exact (Set.disjoint_left.mp dis au ((h a b at' bt).symm ▸ bv))

omit [T2Space X] in
theorem simpleFibers_open_on {D : Set Y} (cl : IsClosedMap f) (surj : Surjective f)
    (loc : ∀ x, f x∈D → ∃ U : Set X, IsOpen U ∧ x∈U ∧ InjOn f U) :
    IsOpen ((↑) ⁻¹' simpleFibers f : Set D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨x,hx⟩ := surj y.val
  obtain ⟨U,u,xu,inj⟩ := loc x (hx ▸ y.property)
  have outside : y.val∉f '' Uᶜ := by
    rintro ⟨b,hb,by'⟩
    exact hb ((hy x b hx by') ▸ xu)
  have n := (cl Uᶜ u.isClosed_compl).isOpen_compl.mem_nhds outside
  filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually n] with t ht
  intro a b ea eb
  have ma : a∈U := by by_contra ha; exact ht ⟨a,ha,ea⟩
  have mb : b∈U := by by_contra hb; exact ht ⟨b,hb,eb⟩
  exact inj ma mb (ea.trans eb.symm)

theorem injective_of_simple_regular_fiber {D : Set Y} (op : IsOpenMap f) (cl : IsClosedMap f)
    (surj : Surjective f) (connected : IsPreconnected D) (dense : Dense D)
    (loc : ∀ x, f x∈D → ∃ U : Set X, IsOpen U ∧ x∈U ∧ InjOn f U)
    (one : (D ∩ simpleFibers f).Nonempty) : Injective f := by
  have c : IsClosed (simpleFibers f) := simpleFibers_closed f op
  have cc : IsClopen ((↑) ⁻¹' simpleFibers f : Set D) :=
    ⟨c.preimage continuous_subtype_val,simpleFibers_open_on f cl surj loc⟩
  have all : D ⊆ simpleFibers f := by
    intro t ht
    have _ : PreconnectedSpace D := Subtype.preconnectedSpace connected
    apply (isPreconnected_univ.subset_isClopen cc ?_ (Set.mem_univ (⟨t,ht⟩:D)))
    obtain ⟨k,kd,ks⟩ := one
    exact ⟨⟨k,kd⟩,Set.mem_univ _,ks⟩
  have total : Set.univ ⊆ simpleFibers f := dense.closure_eq ▸ closure_minimal all c
  intro a b eqn
  exact total (Set.mem_univ _) a b rfl eqn.symm

end OggCES.J0
