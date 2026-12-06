import OggCES.CDTKummerMonodromy

/-! Principal-level powers and commutators fixing a bounded form suffice
to bound its monodromy. This condition is preserved by dilations and sums
of functions with scalar monodromy. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.TraceCongruence CongruenceSubgroup UpperHalfPlane ModularForm Function Ihara
open scoped MatrixGroups Topology Manifold
set_option maxHeartbeats 1800000

structure PrincipalActions {V : Type*} (n ℓ : ℕ) (f : ℍ → V) : Prop where
  powers : ∀ g ∈ Gamma n, g^ℓ ∈ stabilizer f
  comm : ∀ g ∈ Gamma n, ∀ h ∈ Gamma n, g*h*g⁻¹*h⁻¹ ∈ stabilizer f

namespace PrincipalActions
variable {V W U : Type*} {m n ℓ : ℕ} {f : ℍ → V}

theorem weaken (fixed : PrincipalActions n ℓ f) (dvd : n∣m) : PrincipalActions m ℓ f :=
  ⟨fun g hg ↦ fixed.powers g (gamma_anti dvd hg),
    fun g hg h hh ↦ fixed.comm g (gamma_anti dvd hg) h (gamma_anti dvd hh)⟩

theorem comp (fixed : PrincipalActions n ℓ f) (op : V → W) : PrincipalActions n ℓ (op ∘ f) :=
  ⟨fun g hg z ↦ congrArg op (fixed.powers g hg z),fun g hg h hh z ↦ congrArg op (fixed.comm g hg h hh z)⟩

theorem binary {u : ℍ → W} (a : PrincipalActions n ℓ f) (b : PrincipalActions n ℓ u) (op : V → W → U) :
    PrincipalActions n ℓ (fun z ↦ op (f z) (u z)) :=
  ⟨fun g hg z ↦ congrArg₂ op (a.powers g hg z) (b.powers g hg z),
    fun g hg h hh z ↦ congrArg₂ op (a.comm g hg h hh z) (b.comm g hg h hh z)⟩

theorem dilation_pair {p : ℕ} (hp : 0<p) {g : SL(2,ℤ)} (hg : g∈Gamma (n*p)) :
    ∃ h ∈ Gamma n, DilationRel p g h := by
  rw [Nat.mul_comm n p] at hg
  obtain ⟨h,⟨hs,hr⟩,_⟩ := dilation_existsUnique hp g (CongruenceSubgroup.Gamma0_mem.mpr (CongruenceSubgroup.Gamma_mem.mp hg).2.2.1)
  obtain ⟨a,b,_,d⟩ := Gamma_mem.mp (gamma_anti (dvd_mul_left n p) hg)
  exact ⟨h,Gamma_mem.mpr ⟨hr.1 ▸ a,by rw [hr.2.1,Int.cast_mul,b,mul_zero],
    Gamma0_mem.mp hs.1,hr.2.2.2 ▸ d⟩,hr⟩

theorem dilate {p : ℕ} (fixed : PrincipalActions n ℓ f) (hp : 0<p) :
    PrincipalActions (n*p) ℓ (f ∘ dilatePoint p hp) := by
  constructor
  · intro g hg
    obtain ⟨h,hh,rel⟩ := dilation_pair hp hg
    have pw (j : ℕ) : DilationRel p (g^j) (h^j) := by
      induction j with
      | zero => simp only [pow_zero]; exact ⟨rfl,by simp,by simp,rfl⟩
      | succ j ih => simpa only [pow_succ] using dilation_relation_mul ih rel
    exact (fixed_dilate_iff f hp (pw ℓ)).mpr (fixed.powers h hh)
  · intro g hg h hh
    obtain ⟨u,hu,ru⟩ := dilation_pair hp hg
    obtain ⟨v,hv,rv⟩ := dilation_pair hp hh
    have rel := dilation_relation_mul
      (dilation_relation_mul (dilation_relation_mul ru rv) (dilation_relation_inv ru))
      (dilation_relation_inv rv)
    exact (fixed_dilate_iff f hp rel).mpr (fixed.comm u hu v hv)

end PrincipalActions

namespace BoundedForm
variable {n ℓ : ℕ} (a : BoundedForm n)

/-- The actual finite-index normal core of the stabilizer; the assumptions
permit a whole vector space of characters, including rational traces. -/
def kernelOfActions (hn : 0<n) (fix : PrincipalActions n ℓ a.f) : KummerKernel n ℓ := by
  let H := stabilizer a.f
  have _ := a.finite
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_le a.stabilizer_includes
  let L := WidthKernel.ofGroup H ((width_anti a.stabilizer_includes).trans a.width)
  let K := L.intersection (.principal hn)
  refine { toWidthKernel := K, principal := fun _ h ↦ h.2, powers := ?_, comm := ?_ }
  · intro g hg
    refine ⟨fun t ↦ ?_, (Gamma n).pow_mem hg ℓ⟩
    rw [← conj_pow]
    exact fix.powers _ ((Gamma_normal n).conj_mem g hg t)
  · intro g hg h hh
    refine ⟨fun t ↦ ?_, (Gamma n).mul_mem ((Gamma n).mul_mem ((Gamma n).mul_mem hg hh)
      ((Gamma n).inv_mem hg)) ((Gamma n).inv_mem hh)⟩
    have eqn : t*(g*h*g⁻¹*h⁻¹)*t⁻¹ =
        (t*g*t⁻¹)*(t*h*t⁻¹)*(t*g*t⁻¹)⁻¹*(t*h*t⁻¹)⁻¹ := by group
    rw [eqn]
    exact fix.comm _ ((Gamma_normal n).conj_mem g hg t) _ ((Gamma_normal n).conj_mem h hh t)

theorem kernelOfActions_fixes (hn : 0<n) (fix : PrincipalActions n ℓ a.f) :
    (a.kernelOfActions hn fix).group ≤ stabilizer a.f := fun _ h ↦ (stabilizer a.f).normalCore_le h.1

theorem principalActions_of_power (hl : 0<ℓ) (hp : Gamma n ≤ stabilizer (a.f^ℓ)) :
    PrincipalActions n ℓ a.f :=
  ⟨fun _ hg ↦ a.radical_powers hl hp hg,fun _ hg _ hh ↦ a.radical_comm hl hp hg hh⟩
end BoundedForm
end OggCES.CDT.WeakFields
