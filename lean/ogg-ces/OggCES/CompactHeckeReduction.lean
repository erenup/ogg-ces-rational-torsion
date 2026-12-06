import OggCES.CompactHeckeCorrespondence
import OggCES.CompactHeckeTorsionCriterion
import OggCES.ProperPrimaryReduction

/-! The compact correspondence descends to the Weil class group. For a
proper Jacobian model, the good-prime divisibility criterion only needs
the action on the special fiber and the degree-zero boundary. -/

local prefix:max "↧" => CommRingCat.of


section
noncomputable section

namespace OggCES.J0.CompactHecke
open CategoryTheory AlgebraicGeometry Scheme MonObj
open GlobalTate NormalizedCharts CompactWeil IntegralFourier LargePrime AffineGroupReduction FourierDivisor
open scoped MonObj

variable {N r : ℕ} (hn : 0<N) (hr : r≠0)

def classOp : classGroup ℚ N hn.ne' →+ classGroup ℚ N hn.ne' :=
  QuotientAddGroup.map _ _ (onDivisors hn.ne' hr) (by
    intro x hx
    rw [← principal_range hn] at hx
    obtain ⟨f,rfl⟩ := hx
    change onDivisors hn.ne' hr (RationalLevel.principal hn f) ∈ (CompactWeil.principal ℚ N hn.ne').range
    rw [principal_correspondence,← principal_range hn]
    exact ⟨_,rfl⟩)

@[simp] theorem classOp_mk (d : Weil (model ℚ N hn.ne')) :
    classOp hn hr (toClass hn d)=toClass hn (onDivisors hn.ne' hr d) := rfl

/-- Every primary Weil class has degree zero, so it has an image under
any realization of the degree-zero classes in the Jacobian. -/
def primaryClass {ℓ k : ℕ} (hl : ℓ≠0) (x : classGroup ℚ N hn.ne') (hx : ℓ^k • x=0) :
    degreeZeroClasses ℚ N hn.ne' := ⟨x,torsion_degree_zero ℚ N hn.ne' (pow_ne_zero _ hl) hx⟩

variable (p : ℕ) [Fact p.Prime] (G : Grp (Over (Spec ↧ℤ_[p]))) [IsProper G.X.hom] [IsCommMonObj G.X]
local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra

/-- An equality of specializations gives the good Hecke eigenvalue on
primary classes, including when the good prime is ℓ. -/
theorem primary_eigenvalue_of_specialization {ℓ k : ℕ} (hl : ℓ.Prime) (odd : 2<ℓ)
    [IsFinite (powerMap G ℓ).hom.hom.left]
    (point : Multiplicative (degreeZeroClasses ℚ N hn.ne') →*
      ((Spec ↧ℚ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X)) (inj : Function.Injective point)
    (a b : degreeZeroClasses ℚ N hn.ne')
    (ha : ℓ^k • a.val=0) (hb : ℓ^k • b.val=0)
    (special : properReduction p G (point (.ofAdd b)) =
      properReduction p G (point (.ofAdd a)) ^ (p+1)) :
    b.val=(p+1) • a.val := by
  have one (x : degreeZeroClasses ℚ N hn.ne') (h : ℓ^k • x.val=0) :
      point (.ofAdd x) ^ (ℓ^k)=1 := by
    rw [← map_pow]
    have hz : ℓ^k • x=0 := Subtype.ext h
    change point (.ofAdd (ℓ^k • x))=1
    rw [hz]
    exact map_one point
  have eqn : point (.ofAdd b)=point (.ofAdd a)^(p+1) := by
    apply properReduction_primary p G ℓ hl odd
    · exact ⟨k,one b hb⟩
    · refine ⟨k,?_⟩
      rw [← pow_mul,Nat.mul_comm,pow_mul,one a ha,one_pow]
    · rw [map_pow]
      exact special
  rw [← map_pow] at eqn
  exact congrArg (fun z : Multiplicative (degreeZeroClasses ℚ N hn.ne') ↦ z.toAdd.val) (inj eqn)

variable {p G}

/-- At a good prime this applies to the actual rational norm and compact
Weil correspondence. Specialization is needed only on primary classes. -/
theorem divisibility_of_specialization {ℓ : ℕ} [Fact ℓ.Prime] (odd : 2<ℓ)
    (hp : p.Prime) [IsFinite (powerMap G ℓ).hom.hom.left]
    (point : Multiplicative (degreeZeroClasses ℚ N hn.ne') →*
      ((Spec ↧ℚ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X)) (inj : Function.Injective point)
    (cusptors : ∀ b : Weil (model ℚ N hn.ne'), deg hn b=0 → toOpen hn b=0 →
      IsOfFinAddOrder (toClass hn b))
    (boundary : ∀ b : Weil (model ℚ N hn.ne'), deg hn b=0 → toOpen hn b=0 →
      onDivisors hn.ne' hp.ne_zero b=(p+1) • b)
    (special : ∀ (a b : degreeZeroClasses ℚ N hn.ne') (k : ℕ), ℓ^k • a.val=0 →
      b.val=classOp hn hp.ne_zero a.val →
      properReduction p G (point (.ofAdd b)) = properReduction p G (point (.ofAdd a))^(p+1))
    (f : Functions N) (hf : Allowed (openDivisor hn.ne') ℓ f) :
    ∃ (m : ℕ) (g : Functions N), ℓ.Coprime m ∧
      m • RationalLevel.principal hn (HeckeAtPrime.theta p (AffineHecke.onFunctions N p hn.ne' hp.ne_zero) f) =
        ℓ • RationalLevel.principal hn g := by
  apply divisibility_of_primary hn hp (onDivisors hn.ne' hp.ne_zero)
    (principal_correspondence hn.ne' hp.ne_zero) cusptors boundary _ f hf
  intro d k kill
  have hl := (Fact.out : ℓ.Prime)
  let a := primaryClass hn hl.ne_zero (toClass hn d) kill
  have kill' : ℓ^k • classOp hn hp.ne_zero a.val=0 := by
    rw [← map_nsmul,show ℓ^k • a.val=0 from kill,map_zero]
  let b := primaryClass hn hl.ne_zero (classOp hn hp.ne_zero a.val) kill'
  exact primary_eigenvalue_of_specialization hn p G hl odd point inj a b kill kill' (special a b k kill rfl)

set_option maxRecDepth 4096 in
/-- Global form of the criterion using the actual compact norm and
ramification correspondence at each prime away from the level. -/
theorem goodHeckeDivisibility_of_boundary_and_primary {ℓ : ℕ} [Fact ℓ.Prime]
    (cusptors : ∀ {L} (hL : 0<L) (b : Weil (model ℚ L hL.ne')),
      deg hL b=0 → toOpen hL b=0 → IsOfFinAddOrder (toClass hL b))
    (boundary : ∀ {L q} (hL : 0<L) (hq : q.Prime), ¬q∣L → ∀ b : Weil (model ℚ L hL.ne'),
      deg hL b=0 → toOpen hL b=0 → onDivisors hL.ne' hq.ne_zero b=(q+1) • b)
    (primary : ∀ {L q} (hL : 0<L) (hq : q.Prime), ¬q∣L → ∀ (d : Weil (model ℚ L hL.ne')) (k : ℕ),
      ℓ^k • toClass hL d=0 → classOp hL hq.ne_zero (toClass hL d)=(q+1) • toClass hL d) :
    RationalLevel.GoodHeckeDivisibility ℓ := by
  intro L q hL hq good f hf
  apply divisibility_of_primary hL hq (onDivisors hL.ne' hq.ne_zero)
    (principal_correspondence hL.ne' hq.ne_zero) (cusptors hL) (boundary hL hq good) _ f hf
  intro d k h
  exact primary hL hq good d k h

end OggCES.J0.CompactHecke
