module
public import OggCES.CDTCompositumStabilizer
public import OggCES.MeromorphicModularity
public import Mathlib.GroupTheory.PGroup

/-! The common monodromy of an integral Fourier radical and its conjugates
is elementary abelian over the principal congruence group. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence CongruenceSubgroup UpperHalfPlane Filter Function
  ModularForm
open scoped MatrixGroups Topology Manifold
set_option maxHeartbeats 1600000

structure PowerKernel (n ℓ : ℕ) extends WidthKernel n where
  principal : group ≤ Gamma n
  powers : ∀ g ∈ Gamma n, g^ℓ ∈ group

structure KummerKernel (n ℓ : ℕ) extends PowerKernel n ℓ where
  comm : ∀ g ∈ Gamma n, ∀ h ∈ Gamma n, g*h*g⁻¹*h⁻¹ ∈ group

namespace BoundedForm
variable {n ℓ : ℕ} (a : BoundedForm n)

theorem radical_scalar (hl : 0<ℓ) (hp : Gamma n ≤ stabilizer (a.f^ℓ))
    {g : SL(2,ℤ)} (hg : g ∈ Gamma n) :
    ∃ c : ℂ, c^ℓ=1 ∧ ∀ z : ℍ, a.f (g • z) = c*a.f z := by
  let F := a.f ∘ ofComplex
  have normal : MeromorphicNFOn F {z | 0<z.im} := fun _ hz ↦
    ((UpperHalfPlane.mdifferentiable_iff.mp a.modular.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)).meromorphicNFAt
  obtain ⟨c,hc,trans⟩ := meromorphicRoot_transform_scalar (f:=F^ℓ) hl normal
    (fun _ ↦ EventuallyEq.rfl) g (fun z ↦ by simpa [F] using hp hg z)
  exact ⟨c,hc,fun z ↦ by simpa [F] using trans z⟩

theorem radical_powers (hl : 0<ℓ) (hp : Gamma n ≤ stabilizer (a.f^ℓ))
    {g : SL(2,ℤ)} (hg : g ∈ Gamma n) : g^ℓ ∈ stabilizer a.f := by
  obtain ⟨c,hc,trans⟩ := a.radical_scalar hl hp hg
  have iter (k : ℕ) (z : ℍ) : a.f (g^k • z)=c^k*a.f z := by
    induction k generalizing z with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,mul_smul,ih,trans,mul_assoc]
  intro z
  rw [iter,hc,one_mul]

theorem radical_comm (hl : 0<ℓ) (hp : Gamma n ≤ stabilizer (a.f^ℓ))
    {g h : SL(2,ℤ)} (hg : g ∈ Gamma n) (hh : h ∈ Gamma n) :
    g*h*g⁻¹*h⁻¹ ∈ stabilizer a.f := by
  obtain ⟨c,_,cg⟩ := a.radical_scalar hl hp hg
  obtain ⟨d,_,ch⟩ := a.radical_scalar hl hp hh
  intro z
  let w := g⁻¹ • (h⁻¹ • z)
  have eqn : a.f (g • (h • w)) = a.f (h • (g • w)) := by
    rw [cg,ch,ch,cg]
    ring
  simpa only [w,mul_smul,smul_inv_smul] using eqn

def kummerKernel (hn : 0<n) (hl : 0<ℓ) (hp : Gamma n ≤ stabilizer (a.f^ℓ)) :
    KummerKernel n ℓ := by
  let H := stabilizer a.f
  have _ := a.finite
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_le a.stabilizer_includes
  let L := WidthKernel.ofGroup H ((width_anti a.stabilizer_includes).trans a.width)
  let K := L.intersection (.principal hn)
  refine { toWidthKernel := K, principal := fun _ h ↦ h.2, powers := ?_, comm := ?_ }
  · intro g hg
    refine ⟨fun t ↦ ?_, (Gamma n).pow_mem hg ℓ⟩
    rw [← conj_pow]
    exact a.radical_powers hl hp ((Gamma_normal n).conj_mem g hg t)
  · intro g hg h hh
    refine ⟨fun t ↦ ?_, (Gamma n).mul_mem ((Gamma n).mul_mem ((Gamma n).mul_mem hg hh)
      ((Gamma n).inv_mem hg)) ((Gamma n).inv_mem hh)⟩
    have eqn : t*(g*h*g⁻¹*h⁻¹)*t⁻¹ =
        (t*g*t⁻¹)*(t*h*t⁻¹)*(t*g*t⁻¹)⁻¹*(t*h*t⁻¹)⁻¹ := by group
    rw [eqn]
    exact a.radical_comm hl hp ((Gamma_normal n).conj_mem g hg t) ((Gamma_normal n).conj_mem h hh t)

theorem kummerKernel_fixes (hn : 0<n) (hl : 0<ℓ) (hp : Gamma n ≤ stabilizer (a.f^ℓ)) :
    (a.kummerKernel hn hl hp).group ≤ stabilizer a.f :=
  fun _ hg ↦ (stabilizer a.f).normalCore_le hg.1

theorem radical_dilate {p : ℕ} (hp : 0<p) (inv : Gamma n ≤ stabilizer (a.f^ℓ)) :
    Gamma (n*p) ≤ stabilizer ((a.dilate hp).f^ℓ) := by
  have eqn : (a.dilate hp).f^ℓ = (a.f^ℓ) ∘ dilatePoint p hp := by
    funext z
    simp only [Pi.pow_apply,Function.comp_apply]
    rfl
  rw [eqn,Nat.mul_comm n p]
  exact (Ihara.fixed_principal_dilation (a.f^ℓ) hp n).1 inv

end BoundedForm

namespace PowerKernel
variable {m n ℓ : ℕ}

def intersectAt (K : PowerKernel n ℓ) (D : PowerKernel m ℓ) (dvd : n∣m) :
    PowerKernel m ℓ where
  group := K.group ⊓ D.group
  normal := by have _ := K.normal; have _ := D.normal; infer_instance
  finite := by have _ := K.finite; have _ := D.finite; infer_instance
  width := by rw [width_inf]; exact Nat.lcm_dvd (K.width.trans dvd) D.width
  principal := fun _ h ↦ D.principal h.2
  powers := fun g hg ↦ ⟨K.powers g (gamma_anti dvd hg),D.powers g hg⟩

instance normalSubgroup (K : PowerKernel n ℓ) : (K.group.subgroupOf (Gamma n)).Normal := by
  have _ := K.normal
  infer_instance

end PowerKernel

namespace KummerKernel
variable {m n ℓ : ℕ}

def intersectAt (K : KummerKernel n ℓ) (D : KummerKernel m ℓ) (dvd : n∣m) :
    KummerKernel m ℓ where
  group := K.group ⊓ D.group
  normal := by have _ := K.normal; have _ := D.normal; infer_instance
  finite := by have _ := K.finite; have _ := D.finite; infer_instance
  width := by rw [width_inf]; exact Nat.lcm_dvd (K.width.trans dvd) D.width
  principal := fun _ h ↦ D.principal h.2
  powers := fun g hg ↦ ⟨K.powers g (gamma_anti dvd hg),D.powers g hg⟩
  comm := fun g hg h hh ↦ ⟨K.comm g (gamma_anti dvd hg) h (gamma_anti dvd hh),D.comm g hg h hh⟩

instance normalSubgroup (K : KummerKernel n ℓ) : (K.group.subgroupOf (Gamma n)).Normal := by
  have _ := K.normal
  infer_instance

theorem isPGroup_quotient (K : KummerKernel n ℓ) :
    IsPGroup ℓ (Gamma n ⧸ K.group.subgroupOf (Gamma n)) := by
  refine isPGroup_iff_pow_pow_eq_one.mpr fun x ↦ QuotientGroup.induction_on x fun g ↦ ⟨1,?_⟩
  rw [pow_one,← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact K.powers g g.property

theorem quotient_mul_comm (K : KummerKernel n ℓ) (x y : Gamma n ⧸ K.group.subgroupOf (Gamma n)) :
    x*y=y*x := by
  induction x using QuotientGroup.induction_on with | _ a
  induction y using QuotientGroup.induction_on with | _ b
  have triv : ((a*b*a⁻¹*b⁻¹ : Gamma n) : Gamma n ⧸ K.group.subgroupOf (Gamma n)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (K.comm a a.property b b.property)
  simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv,mul_inv_eq_one] at triv
  exact (mul_inv_eq_iff_eq_mul).mp triv

end KummerKernel
end OggCES.CDT.WeakFields
