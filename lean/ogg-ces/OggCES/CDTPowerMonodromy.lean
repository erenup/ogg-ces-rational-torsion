import OggCES.CDTKummerDegreeStep

/-! Bounded subfields for arbitrary finite monodromy of bounded exponent. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence CongruenceSubgroup UpperHalfPlane OggCES.CDT.Ihara
open scoped MatrixGroups
attribute [local instance 2100] boundedIntermediateModule
attribute [local instance 2000] rModule mModule

def PrincipalPowers {V : Type*} (n m : ℕ) (f : ℍ → V) : Prop :=
  ∀ g ∈ Gamma n, g^m ∈ stabilizer f

namespace PrincipalPowers
variable {V : Type*} {n m d p : ℕ} {f : ℍ → V}

theorem weaken (h : PrincipalPowers n m f) (dvd : n∣d) : PrincipalPowers d m f :=
  fun g hg ↦ h g (gamma_anti dvd hg)

theorem dilate (h : PrincipalPowers n m f) (hp : 0<p) : PrincipalPowers (n*p) m (f ∘ dilatePoint p hp) := by
  intro g hg
  obtain ⟨u,hu,rel⟩ := PrincipalActions.dilation_pair hp hg
  have pw (j : ℕ) : DilationRel p (g^j) (u^j) := by
    induction j with
    | zero => simp only [pow_zero]; exact ⟨rfl,by simp,by simp,rfl⟩
    | succ j ih => simpa only [pow_succ] using dilation_relation_mul ih rel
  exact (fixed_dilate_iff f hp (pw m)).mpr (h u hu)
end PrincipalPowers

namespace BoundedForm
variable {n m : ℕ} (a : BoundedForm n)

def kernelOfPowers (hn : 0<n) (fixed : PrincipalPowers n m a.f) : PowerKernel n m := by
  let H := stabilizer a.f
  have _ := a.finite
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_le a.stabilizer_includes
  let L := WidthKernel.ofGroup H ((width_anti a.stabilizer_includes).trans a.width)
  let K := L.intersection (.principal hn)
  refine { toWidthKernel := K, principal := fun _ h ↦ h.2, powers := ?_ }
  intro g hg
  refine ⟨fun t ↦ ?_, (Gamma n).pow_mem hg m⟩
  rw [← conj_pow]
  exact fixed _ ((Gamma_normal n).conj_mem g hg t)

theorem kernelOfPowers_fixes (hn : 0<n) (fixed : PrincipalPowers n m a.f) :
    (a.kernelOfPowers hn fixed).group ≤ stabilizer a.f := fun _ h ↦ (stabilizer a.f).normalCore_le h.1
end BoundedForm

namespace PowerKernel
variable {m n ℓ p : ℕ}

def relativeDegree (hn : 0<n) (K : PowerKernel (2*n) ℓ) : ℕ :=
  Module.finrank base (K.fixedField hn)/Module.finrank base (M n)

theorem relativeDegree_pos (hn : 0<n) (K : PowerKernel (2*n) ℓ)
    [FiniteDimensional base (R n)] : 0<K.relativeDegree hn := by
  have fin (U : IntermediateField base PuiseuxAmbient) (incl : U ≤ R n) :
      FiniteDimensional base U := FiniteDimensional.of_injective
    (IntermediateField.inclusion incl).toLinearMap (IntermediateField.inclusion incl).injective
  have _ := fin _ (principal_le_weak n)
  have _ := fin _ (K.fixedField_le_weak hn)
  let f := IntermediateField.inclusion (K.principal_le_fixedField hn)
  exact Nat.div_pos (LinearMap.finrank_le_finrank_of_injective (f:=f.toLinearMap) f.injective) Module.finrank_pos

theorem double_of_powers {n₀ : ℕ} (h₀ : 0<n₀) (hn : 0<n) (hp : 0<p)
    [FiniteDimensional base (R (n*p))] (a : BoundedForm (2*n₀)) (dvd : n₀∣n)
    (actions : PrincipalPowers (2*n₀) ℓ a.f) (exc : a.f ∉ congruence 0)
    (K : PowerKernel (2*n) ℓ) (fix : K.group ≤ stabilizer a.f) (indep : K.EdgeLift p) :
    ∃ D : PowerKernel (2*(n*p)) ℓ, D.group ≤ K.group ∧
      2*K.relativeDegree hn ≤ D.relativeDegree (Nat.mul_pos hn hp) := by
  let b := a.dilate hp
  have dvd' : (2*n₀)*p ∣ 2*(n*p) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ dvd) _
  let c := b.weaken dvd'
  have invc : PrincipalPowers (2*(n*p)) ℓ c.f := (actions.dilate hp).weaken dvd'
  have size := Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hn hp)
  let H := c.kernelOfPowers size invc
  have levels : 2*n∣2*(n*p) := Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
  let D := K.intersectAt H levels
  have fixb : D.group ≤ stabilizer b.f := (show D.group ≤ H.group from inf_le_right).trans
    (c.kernelOfPowers_fixes size invc)
  have old := K.fixedField_mono hn (Nat.mul_pos hn hp) D (dvd_mul_right _ _) (show D.group≤K.group from inf_le_left)
  have new : b.value ∈ D.fixedField (Nat.mul_pos hn hp) := by
    change b.value ∈ R (n*p) ∧ _
    refine ⟨?_,b.mem_fixedRealizationField fixb⟩
    exact R_mono (Nat.mul_pos h₀ hp) (Nat.mul_pos hn hp) (Nat.mul_dvd_mul_right dvd _) (a.dilate_mem_weak h₀ hp)
  exact ⟨D,inf_le_left,bounded_subfield_degree_double hn hp (K.principal_le_fixedField hn)
    (K.fixedField_le_weak hn) old (D.principal_le_fixedField _) (D.fixedField_le_weak _) new
    (K.new_dilate hn hp a exc fix indep)⟩


/-- Every prime divisor of the order of the principal quotient divides
its prescribed exponent, including when the quotient is nonabelian. -/
theorem quotient_prime_dvd {q : ℕ} [Fact q.Prime] (K : PowerKernel n ℓ)
    (dvd : q ∣ Nat.card (Abelianization (Gamma n ⧸ K.group.subgroupOf (Gamma n)))) : q∣ℓ := by
  let _ := K.finite
  let Q := Gamma n ⧸ K.group.subgroupOf (Gamma n)
  have fin : Finite Q := inferInstanceAs (Finite (Gamma n ⧸ K.group.subgroupOf (Gamma n)))
  have all : Nat.card (Abelianization Q) ∣ Nat.card Q :=
    Subgroup.card_dvd_of_surjective (QuotientGroup.mk' (commutator Q)) (QuotientGroup.mk'_surjective (commutator Q))
  obtain ⟨x,eqn⟩ := exists_prime_orderOf_dvd_card' (G:=Q) q (dvd.trans all)
  rw [← eqn]
  apply orderOf_dvd_of_pow_eq_one
  induction x using QuotientGroup.induction_on with | _ g
  rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact K.powers g g.property

end PowerKernel
end OggCES.CDT.WeakFields
