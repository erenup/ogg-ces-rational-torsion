module

public import OggCES.CDTIharaOrbitIndex
public import OggCES.CDTIharaJointCSP
public import OggCES.CDTPowerMonodromy

/-! Finite families of bounded forms and their stabilizers under iterated dilation. -/

@[expose] public section

noncomputable section

namespace OggCES.CDT.WeakFields

open J0 J0.CongruenceFourier J0.TraceCongruence OggCES.CDT.Ihara CongruenceSubgroup
open scoped MatrixGroups

def familyStabilizer {n : ℕ} {ι : Type*} (a : ι → BoundedForm n) : Subgroup (Gamma n) :=
  ⨅ i, (stabilizer (a i).f).subgroupOf (Gamma n)

theorem mem_familyStabilizer {n : ℕ} {ι : Type*} (a : ι → BoundedForm n) (g : Gamma n) :
    g ∈ familyStabilizer a ↔ ∀ i, g.val ∈ stabilizer (a i).f := Subgroup.mem_iInf

/-- All coordinates in the tuple are bounded at infinity, and their
monodromy has exponent dividing the fixed integer m at every later level. -/
structure OrbitPacket (n m : ℕ) where
  ι : Type
  finite : Finite ι
  a : ι → BoundedForm n
  powers : ∀ i, PrincipalPowers n m (a i).f

namespace OrbitPacket

variable {n m : ℕ} (P : OrbitPacket n m)

def size := (familyStabilizer P.a).index

/-- A uniform subgroup with bounded exponent and the required cusp width
fixing all members of the packet. -/
theorem exists_kernel (hn : 0 < n) :
    ∃ K : PowerKernel n m, ∀ i, K.group ≤ stabilizer (P.a i).f := by
  classical
  let _ := P.finite
  let _ := Fintype.ofFinite P.ι
  have aux (s : Finset P.ι) : ∃ K : PowerKernel n m, ∀ i ∈ s, K.group ≤ stabilizer (P.a i).f := by
    induction s using Finset.induction_on with
    | empty =>
      let K : PowerKernel n m :=
        { toWidthKernel := WidthKernel.principal hn
          principal := le_rfl
          powers := fun x hx ↦ (Gamma n).pow_mem hx m }
      exact ⟨K, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨K, hk⟩ := ih
      let D := (P.a i).kernelOfPowers hn (P.powers i)
      refine ⟨K.intersectAt D (dvd_refl _), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact (show K.group ⊓ D.group ≤ D.group from inf_le_right).trans
          ((P.a _).kernelOfPowers_fixes hn _)
      · exact (show K.group ⊓ D.group ≤ K.group from inf_le_left).trans (hk _ h)
  obtain ⟨K, hk⟩ := aux Finset.univ
  exact ⟨K, fun i ↦ hk i (Finset.mem_univ i)⟩

def step {p : ℕ} (hp : 0 < p) : OrbitPacket (n * p) m where
  ι := Bool × P.ι
  finite := by let _ := P.finite; infer_instance
  a v := match v.1 with
    | false => (P.a v.2).weaken (dvd_mul_right _ _)
    | true => (P.a v.2).dilate hp
  powers v := by
    rcases v with ⟨b,i⟩
    cases b
    · exact (P.powers i).weaken (dvd_mul_right _ _)
    · exact (P.powers i).dilate hp

theorem step_size {p : ℕ} (hp : 0 < p) (cop : n.Coprime p)
    {Q : Type*} [Group Q] (f : Gamma n →* Q) (S : Subgroup Q)
    (stabs : S.comap f = familyStabilizer P.a) :
    (P.step hp).size = (S.prod S).relIndex (principalEdgeImage (p := p) f) := by
  let k := (primeLevelFirst cop)
  let t := (edgePair (p := p) f).comp (edgeReduction n p).ker.subtype
  have eqn : (familyStabilizer (P.step hp).a).comap k = (S.prod S).comap t := by
    ext e
    have compat (g : Gamma n) : f g ∈ S ↔ ∀ i, g.val ∈ stabilizer (P.a i).f := by
      change g ∈ S.comap f ↔ _
      rw [stabs,mem_familyStabilizer]
    change k e ∈ familyStabilizer (P.step hp).a ↔ t e ∈ S.prod S
    rw [mem_familyStabilizer]
    constructor
    · intro h
      exact ⟨(compat _).mpr (fun i ↦ h (false,i)),
        (compat _).mpr (fun i ↦ (fixed_dilate_iff _ hp e.val.property).mp (h (true,i)))⟩
    · rintro ⟨h0,h1⟩ ⟨b,i⟩
      cases b
      · exact (compat _).mp h0 i
      · exact (fixed_dilate_iff _ hp e.val.property).mpr ((compat _).mp h1 i)
  have ran : t.range = principalEdgeImage (p := p) f := by
    rw [show t = (edgePair (p := p) f).comp (edgeReduction n p).ker.subtype from rfl,
      MonoidHom.range_comp, Subgroup.range_subtype]
    rfl
  rw [size, ← Subgroup.index_comap_of_surjective (familyStabilizer (P.step hp).a)
    (primeLevelFirst_surjective hp cop), eqn, Subgroup.index_comap, ran]

end OrbitPacket
end OggCES.CDT.WeakFields
