module

public import OggCES.OrbitCoreFixedField
public import OggCES.CompletedDeterminant
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Int.Order.Units

/-! The finite residual scalar group at level m and its simultaneous
sign-eigenspace decomposition on the entire principal fixed field. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open CongruenceSubgroup Function
open scoped MatrixGroups
attribute [local instance] Gamma_normal

local instance : CharZero PuiseuxAmbient :=
  (RingHom.charZero_iff (ϕ := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective).mp inferInstance

local instance (m : ℕ+) : CharZero (principalFixed m) :=
  (tower.subtype.comp (principalFixed m).subtype).charZero

/-- The local central scalar residues which remain after taking all
j-orbits at the specified level. -/
def scalarResidues (m : ℕ+) : Subgroup SL(2,ZMod m) := (Gamma0 m).normalCore.map (reduceSL m)

instance (m : ℕ+) : Finite (scalarResidues m) := by
  let _ : NeZero (m:ℕ) := ⟨m.property.ne'⟩
  infer_instance

def residueLift {m : ℕ+} (v : scalarResidues m) : SL(2,ℤ) := v.property.choose

theorem residueLift_mem {m : ℕ+} (v : scalarResidues m) : residueLift v ∈ (Gamma0 m).normalCore :=
  v.property.choose_spec.1

theorem residueLift_spec {m : ℕ+} (v : scalarResidues m) : reduceSL m (residueLift v) = v.val :=
  v.property.choose_spec.2

theorem scalarResidue_square {m : ℕ+} (v : scalarResidues m) : v*v=1 := by
  apply Subtype.ext
  change v.val*v.val=1
  rw [← residueLift_spec v,← map_mul,← pow_two]
  exact Gamma_mem'.mp (gammaZeroCore_square (residueLift_mem v))

theorem scalarResidue_comm {m : ℕ+} (a b : scalarResidues m) : a*b=b*a := by
  have inv (x : scalarResidues m) : x⁻¹=x := inv_eq_of_mul_eq_one_left (scalarResidue_square x)
  calc a*b = (a*b)⁻¹ := (inv _).symm
       _ = b*a := by rw [mul_inv_rev,inv,inv]

def scalarSlash {m : ℕ+} (v : scalarResidues m) : principalFixed m →+* principalFixed m :=
  ((modularSlash (residueLift v)).toRingHom.comp (principalFixed m).subtype).codRestrict _
    fun x ↦ modularSlash_mem_principalFixed _ x.property

theorem scalarSlash_rep {m : ℕ+} (v : scalarResidues m) {g : SL(2,ℤ)}
    (rep : reduceSL m g = v.val) (x : principalFixed m) :
    (scalarSlash v x).val = modularSlash g x.val :=
  modularSlash_eq_of_coset x.property ((matrix_class_iff m _ _).mpr ((residueLift_spec v).trans rep.symm))

theorem scalarSlash_one {m : ℕ+} (x : principalFixed m) : scalarSlash 1 x=x :=
  Subtype.ext ((scalarSlash_rep 1 (map_one _) x).trans (modularSlash_one x.val))

theorem scalarSlash_mul {m : ℕ+} (a b : scalarResidues m) (x : principalFixed m) :
    scalarSlash (a*b) x = scalarSlash b (scalarSlash a x) := by
  apply Subtype.ext
  have cls : reduceSL m (residueLift a*residueLift b) = (a*b).val := by
    rw [map_mul,residueLift_spec,residueLift_spec]; rfl
  exact (scalarSlash_rep (a*b) cls x).trans (modularSlash_mul _ _ _)

theorem scalarSlash_twice {m : ℕ+} (v : scalarResidues m) (x : principalFixed m) :
    scalarSlash v (scalarSlash v x)=x := by rw [← scalarSlash_mul,scalarResidue_square,scalarSlash_one]

theorem scalarSlash_comm {m : ℕ+} (a b : scalarResidues m) (x : principalFixed m) :
    scalarSlash a (scalarSlash b x) = scalarSlash b (scalarSlash a x) := by
  rw [← scalarSlash_mul,scalarResidue_comm,scalarSlash_mul]

private def eitherSign {m : ℕ+} (v : scalarResidues m) (x : principalFixed m) : Prop :=
  scalarSlash v x = x ∨ scalarSlash v x = -x

private def partialSigns {m : ℕ+} (s : Finset (scalarResidues m)) : Set (principalFixed m) :=
  {x | ∀ v ∈ s, eitherSign v x}

/-- The projections onto the plus and minus eigenspaces preserve every
other simultaneous sign condition, even for composite moduli. -/
private theorem split_insert {m : ℕ+} (g : scalarResidues m) (s : Finset (scalarResidues m))
    (x : principalFixed m) (hx : x ∈ partialSigns s) :
    let p := (x + scalarSlash g x)/2
    let n := (x - scalarSlash g x)/2
    p ∈ partialSigns (insert g s) ∧ n ∈ partialSigns (insert g s) ∧ p+n=x := by
  classical
  let p := (x + scalarSlash g x)/2
  let n := (x - scalarSlash g x)/2
  have gp : scalarSlash g p = p := by simp only [p,map_div₀,map_add,map_ofNat,scalarSlash_twice,add_comm]
  have gn : scalarSlash g n = -n := by
    simp only [n,map_div₀,map_sub,map_ofNat,scalarSlash_twice]; ring
  have sign (v : scalarResidues m) (hv : v ∈ s) : eitherSign v p ∧ eitherSign v n := by
    rcases hx v hv with h | h
    · exact ⟨.inl (by simp only [p,map_div₀,map_add,map_ofNat,scalarSlash_comm v g,h]),.inl (by simp only [n,map_div₀,map_sub,map_ofNat,scalarSlash_comm v g,h])⟩
    · constructor <;> apply Or.inr
      · simp only [p,map_div₀,map_add,map_ofNat,scalarSlash_comm v g,h,map_neg]; ring
      · simp only [n,map_div₀,map_sub,map_ofNat,scalarSlash_comm v g,h,map_neg]; ring
  refine ⟨fun v hv ↦ ?_,fun v hv ↦ ?_,?_⟩
  · rcases Finset.mem_insert.mp hv with rfl | mem
    · exact Or.inl gp
    · exact (sign v mem).1
  · rcases Finset.mem_insert.mp hv with rfl | mem
    · exact Or.inr gn
    · exact (sign v mem).2
  · ring

private theorem span_signs {m : ℕ+} (s : Finset (scalarResidues m)) :
    AddSubmonoid.closure (partialSigns s) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : partialSigns (m := m) ∅ = Set.univ := Set.eq_univ_of_forall fun _ _ h ↦ (Finset.notMem_empty _ h).elim
    rw [e,AddSubmonoid.closure_univ]
  | insert g s _ ih =>
    apply top_unique
    rw [← ih,AddSubmonoid.closure_le]
    intro x hx
    obtain ⟨hp,hn,et⟩ := split_insert g s x hx
    exact et ▸ (AddSubmonoid.closure (partialSigns (insert g s))).add_mem (AddSubmonoid.subset_closure hp) (AddSubmonoid.subset_closure hn)

private def signedUnit {m : ℕ+} (v : scalarResidues m) (x : principalFixed m) : ℤˣ := by
  classical
  exact if scalarSlash v x = x then 1 else -1

private theorem signedUnit_apply {m : ℕ+} {x : principalFixed m} {v : scalarResidues m}
    (hx : eitherSign v x) : scalarSlash v x = ((signedUnit v x : ℤ) : principalFixed m)*x := by
  classical
  by_cases e : scalarSlash v x = x
  · simp [signedUnit,e]
  · simpa [signedUnit,e] using hx.resolve_left e

/-- A character takes its values in the two honest signs, and acts via
the chosen lift of every residue on this entire principal fixed field. -/
def signEigen {m : ℕ+} (χ : scalarResidues m →* ℤˣ) (x : principalFixed m) : Prop :=
  ∀ v, scalarSlash v x = ((χ v : ℤ) : principalFixed m)*x

private theorem exists_sign_character {m : ℕ+} {x : principalFixed m}
    (hx : ∀ v, eitherSign v x) : ∃ χ : scalarResidues m →* ℤˣ, signEigen χ x := by
  classical
  by_cases zero : x=0
  · exact ⟨1,fun _ ↦ by simp [zero]⟩
  have law (v) := signedUnit_apply (hx v)
  let χ : scalarResidues m →* ℤˣ := {
    toFun := fun v ↦ signedUnit v x
    map_one' := by simp [signedUnit,scalarSlash_one]
    map_mul' := fun v w ↦ by
      apply Units.ext
      apply Int.cast_injective (α := principalFixed m)
      apply mul_right_cancel₀ zero
      calc _ = scalarSlash (v*w) x := (law _).symm
           _ = scalarSlash w (scalarSlash v x) := scalarSlash_mul _ _ _
           _ = _ := by rw [law v,map_mul,map_intCast,law w,Units.val_mul,Int.cast_mul,mul_assoc] }
  exact ⟨χ,law⟩

theorem signEigen_square {m : ℕ+} {χ : scalarResidues m →* ℤˣ} {x : principalFixed m}
    (hx : signEigen χ x) : x.val^2 ∈ coreFixed m := by
  intro g hg
  let v : scalarResidues m := ⟨reduceSL m g,⟨g,hg,rfl⟩⟩
  have e := (scalarSlash_rep v (g := g) rfl x).symm.trans (congrArg Subtype.val (hx v))
  rw [map_pow,e]
  rcases Int.units_eq_one_or (χ v) with h | h <;> simp [h]

/-- Every element is a finite sum of genuine character eigenvectors in its
own principal fiber, and the squares lie in the corresponding j-orbit field. -/
theorem principal_sign_decomposition {m : ℕ+} (x : principalFixed m) :
    ∃ l : List (principalFixed m), l.sum=x ∧ ∀ y ∈ l,
      (∃ χ : scalarResidues m →* ℤˣ, signEigen χ y) ∧ y.val^2 ∈ coreFixed m := by
  classical
  let _ := Fintype.ofFinite (scalarResidues m)
  have e := span_signs (Finset.univ : Finset (scalarResidues m))
  have mem : x ∈ AddSubmonoid.closure (partialSigns Finset.univ) := e ▸ trivial
  obtain ⟨l,hl,sum⟩ := AddSubmonoid.exists_list_of_mem_closure mem
  refine ⟨l,sum,fun y hy ↦ ?_⟩
  obtain ⟨χ,hχ⟩ := exists_sign_character fun v ↦ hl y hy v (Finset.mem_univ v)
  exact ⟨⟨χ,hχ⟩,signEigen_square hχ⟩

/-- Quotients of two vectors of the same character lie in the exact core
fixed field, also when Lean's quotient has zero denominator. -/
theorem signEigen_ratio {m : ℕ+} {χ : scalarResidues m →* ℤˣ} {u v : principalFixed m}
    (hu : signEigen χ u) (hv : signEigen χ v) : u.val / v.val ∈ coreFixed m := by
  intro g hg
  let i : scalarResidues m := ⟨reduceSL m g,⟨g,hg,rfl⟩⟩
  have e (x : principalFixed m) (h : signEigen χ x) :
      modularSlash g x.val = (((χ i : ℤ) : principalFixed m)*x).val :=
    (scalarSlash_rep i (g := g) rfl x).symm.trans (congrArg Subtype.val (h i))
  rw [map_div₀,e u hu,e v hv]
  rcases Int.units_eq_one_or (χ i) with h | h <;> simp [h]

/-- One nonzero eigenvector for each occurring sign character already
generates the whole principal level over its core field, independently of
the element to be expanded. All these finitely many generators have
their squares in the core field. -/
theorem finite_quadratic_generators (m : ℕ+) :
    ∃ S : Finset tower, (∀ y ∈ S, y ∈ principalFixed m ∧ y^2 ∈ coreFixed m) ∧
      Subfield.closure ((coreFixed m : Set tower) ∪ (S : Set tower)) = principalFixed m := by
  classical
  let I := {χ : scalarResidues m →* ℤˣ // ∃ x : principalFixed m, x ≠ 0 ∧ signEigen χ x}
  have _ : Finite (scalarResidues m →* ℤˣ) := Finite.of_injective (fun f ↦ (f : scalarResidues m → ℤˣ)) DFunLike.coe_injective
  let _ := Fintype.ofFinite I
  let v (i : I) := i.property.choose
  have nv (i : I) : v i ≠ 0 := i.property.choose_spec.1
  have ev (i : I) : signEigen i.val (v i) := i.property.choose_spec.2
  let S := Finset.univ.image (fun i : I ↦ (v i).val)
  let E := Subfield.closure ((coreFixed m : Set tower) ∪ (S : Set tower))
  have prop (y : tower) (hy : y ∈ S) : y ∈ principalFixed m ∧ y^2 ∈ coreFixed m := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(v i).property,signEigen_square (ev i)⟩
  refine ⟨S,prop,le_antisymm (Subfield.closure_le.mpr ?_) ?_⟩
  · rintro y (h|h)
    · have inc : Gamma m ≤ (Gamma0 m).normalCore := Subgroup.normal_le_normalCore.mpr (Gamma_le_Gamma0 _)
      exact fun g hg ↦ h g (inc hg)
    · exact (prop y h).1
  · intro y hy
    obtain ⟨l,hl,terms⟩ := principal_sign_decomposition (⟨y,hy⟩ : principalFixed m)
    change y ∈ E
    rw [show y = (principalFixed m).subtype l.sum by rw [hl]; rfl,map_list_sum]
    apply E.list_sum_mem
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    by_cases zero : b=0
    · rw [zero,map_zero]; exact E.zero_mem
    obtain ⟨χ,hχ⟩ := (terms b hb).1
    let i : I := ⟨χ,b,zero,hχ⟩
    have q : b.val/(v i).val ∈ E := Subfield.subset_closure (Or.inl (signEigen_ratio hχ (ev i)))
    have vi : (v i).val ∈ E := Subfield.subset_closure (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have nz : (v i).val ≠ 0 := fun h ↦ nv i (Subtype.ext h)
    change b.val ∈ E
    simpa only [div_mul_cancel₀ _ nz] using E.mul_mem q vi

/-- All Fourier series in the tower belong to a multiquadratic extension
of the j-orbit field. This is an equality of actual ambient subfields. -/
theorem tower_generated_by_orbit_square_roots :
    tower = Subfield.closure {x : PuiseuxAmbient | x ∈ tower ∧ x^2 ∈ orbitTower} := by
  apply le_antisymm
  swap
  · apply Subfield.closure_le.mpr
    exact fun _ h ↦ h.1
  intro x hx
  obtain ⟨m,hm⟩ := exists_principal_fixed (⟨x,hx⟩ : tower)
  obtain ⟨l,sum,hy⟩ := principal_sign_decomposition (⟨⟨x,hx⟩,hm⟩ : principalFixed m)
  let f := tower.subtype.comp (principalFixed m).subtype
  rw [show x = f l.sum by rw [sum]; rfl, map_list_sum]
  apply Subfield.list_sum_mem
  intro z hz
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hz
  exact Subfield.subset_closure ⟨y.val.property,coreFixed_le_orbit m (hy y mem).2⟩

end OggCES.J0.CongruenceFourier
