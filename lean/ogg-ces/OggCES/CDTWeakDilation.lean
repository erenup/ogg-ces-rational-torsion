import OggCES.CDTWeakDegreeDoubling
import OggCES.CDTIharaAmalgam
import OggCES.PlaneFractionModularity

/-! An explicit exceptional weak form has an integral bounded-denominator
dilate at the predicted level, with the polynomial and Laurent shifts tracked. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence UpperHalfPlane ModularForm Function
  Matrix CongruenceSubgroup PowerSeries
open scoped MatrixGroups Topology Manifold

structure BoundedForm (n : ℕ) where
  group : Subgroup SL(2,ℤ)
  finite : group.FiniteIndex
  width : cuspWidth group ∣ n
  cusp : SL(2,ℤ) → ℕ
  positive : ∀ g, 0<cusp g
  f : ℍ → ℂ
  modular : f ∈ weakForms group 0 cusp
  h : ℕ+
  d : ℕ+
  b : ℤ
  series : PowerSeries ℤ
  divides : (h:ℕ) ∣ n
  sums : ∀ z : ℍ, HasSum (fun i : ℕ ↦ (series.coeff i : ℂ)*Periodic.qParam (h:ℕ) z^i)
    (((d:ℕ):ℂ)*Periodic.qParam (h:ℕ) z^(-b)*f z)

namespace BoundedForm
variable {n : ℕ} (a : BoundedForm n)
def value : PuiseuxAmbient := (seriesAt a.h.property X)^a.b *
  seriesAt a.h.property (a.series.map (Int.castRingHom ℂ))/(a.d:ℕ)

theorem value_generator : a.value ∈ boundedGenerators n :=
  ⟨a.group,a.finite,a.width,a.cusp,a.positive,a.f,a.modular,a.h,a.d,a.b,a.series,a.divides,a.sums,rfl⟩

theorem stabilizer_includes : a.group ≤ stabilizer a.f := fun g hg z ↦ by
  simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using congrFun (a.modular.2.1 g hg) z

theorem restricted_exists {p : ℕ} (hp : 0<p) (g : Gamma0 p) :
    ∃! h : descentSubgroup 1 p, DilationRel p g.val h.val := by
  obtain ⟨h,⟨hg,rel⟩,unique⟩ := dilation_existsUnique (M:=1) hp g.val (by simp)
  exact ⟨⟨h,hg⟩,rel,fun t e ↦ Subtype.ext (unique _ ⟨t.property,e⟩)⟩

def restrictedConjugation {p : ℕ} (hp : 0<p) : Gamma0 p →* descentSubgroup 1 p where
  toFun g := (restricted_exists hp g).choose
  map_one' := ((restricted_exists hp 1).unique (restricted_exists hp 1).choose_spec.1
    (show DilationRel p (1:SL(2,ℤ)) (1:SL(2,ℤ)) from ⟨rfl,by simp,by simp,rfl⟩))
  map_mul' g h := (restricted_exists hp (g*h)).unique (restricted_exists hp (g*h)).choose_spec.1
    (Ihara.dilation_relation_mul (restricted_exists hp g).choose_spec.1 (restricted_exists hp h).choose_spec.1)

theorem finite_dilate_stabilizer {p : ℕ} (hp : 0<p) :
    (stabilizer (a.f ∘ dilatePoint p hp)).FiniteIndex := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let ρ := (descentSubgroup 1 p).subtype.comp (restrictedConjugation hp)
  let K := a.group.comap ρ
  let _ : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by
    change (a.group.comap ρ).index ≠ 0
    rw [Subgroup.index_comap]
    exact fun h ↦ (Subgroup.finiteIndex_iff.mp a.finite) (Subgroup.index_eq_zero_of_relIndex_eq_zero h))
  let _ : (K.map (Gamma0 p).subtype).FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  apply Subgroup.finiteIndex_of_le (H:=K.map (Gamma0 p).subtype)
  rintro _ ⟨g,hg,rfl⟩
  exact (Ihara.fixed_dilate_iff a.f hp (restricted_exists hp g).choose_spec.1).mpr (a.stabilizer_includes hg)

def dilate {p : ℕ} (hp : 0<p) : BoundedForm (n*p) := by
  let F := a.f ∘ dilatePoint p hp
  have all : ComplexFourier.AtAllCusps a.f := fun g ↦ ⟨a.cusp g,a.positive g,by
    simpa only [show a.f ∣[(0:ℤ)] g=fun z ↦ a.f (g • z) by funext z; simp [SL_slash_apply]]
      using a.modular.2.2 g⟩
  choose w pos hmod using all.dilate hp
  refine { group := stabilizer F, finite := a.finite_dilate_stabilizer hp,
           width := dilate_width_dvd a.f hp ((width_anti a.stabilizer_includes).trans a.width),
           cusp := w, positive := pos, f := F, modular := ?_,h := a.h,d := a.d,
           b := (p:ℤ)*a.b,series := expand p hp.ne' a.series,
           divides := a.divides.trans (dvd_mul_right _ _),sums := ?_ }
  · refine ⟨a.modular.1.comp (dilate_mdifferentiable p hp),fun g hg ↦ funext fun z ↦ ?_,fun g ↦ ?_⟩
    · simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using hg z
    · simpa only [show F ∣[(0:ℤ)] g = fun z ↦ F (g • z) by funext z; simp [SL_slash_apply]] using hmod g
  · intro z
    let S := a.series.map (Int.castRingHom ℂ)
    have sum : Expansion a.h (fun i ↦ S.coeff i)
        (fun t : ℍ ↦ ((a.d:ℕ):ℂ)*Periodic.qParam (a.h:ℕ) t^(-a.b)*a.f t) := by
      intro t; simpa only [S,coeff_map,Int.coe_castRingHom] using a.sums t
    have ex := expansion_enlarge a.h.property hp sum (dilatePoint p hp z)
    have qp : Periodic.qParam ((a.h:ℕ)*p:ℕ) (dilatePoint p hp z) = Periodic.qParam (a.h:ℕ) z := by
      simp only [Periodic.qParam,dilatePoint,Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
      congr 1
      field_simp [show (p:ℂ)≠0 by exact_mod_cast hp.ne', show ((a.h:ℕ):ℂ)≠0 by exact_mod_cast a.h.property.ne']
    have qpd : Periodic.qParam (a.h:ℕ) (dilatePoint p hp z) = (Periodic.qParam (a.h:ℕ) z)^p :=
      (qParam_power_at_width a.h.property hp (dilatePoint p hp z)).symm.trans (congrArg (fun q : ℂ ↦ q^p) qp)
    simp only [qpd] at ex
    rw [← zpow_natCast (Periodic.qParam (a.h:ℕ) z) p,← _root_.zpow_mul,
      show (p:ℤ)*(-a.b) = -((p:ℤ)*a.b) from mul_neg ..] at ex
    apply ex.congr_fun
    intro i
    rw [show (expand p hp.ne' S).coeff i = (((expand p hp.ne' a.series).coeff i:ℤ):ℂ) by simp [S,← map_expand]]
    exact congrArg (fun t : ℂ ↦ _ * t^i) qp.symm

theorem exists_exceptional {N : ℕ} (hn : 0<N) (exc : M N ≠ R N) :
    ∃ a : BoundedForm (2*N), a.value ∉ M N := by
  by_contra! all
  apply exc
  apply le_antisymm (principal_le_weak _) _
  rw [R,if_neg hn.ne',IntermediateField.adjoin_le_iff]
  rintro x ⟨Γ,fi,wid,w,wp,f,mod,h,d,b,S,div,sums,rfl⟩
  exact all ⟨Γ,fi,wid,w,wp,f,mod,h,d,b,S,div,sums⟩

theorem dilate_mem_weak {N p : ℕ} (hn : 0<N) (hp : 0<p) (a : BoundedForm (2*N)) :
    (a.dilate hp).value ∈ R (N*p) := by
  rw [R,if_neg (Nat.mul_pos hn hp).ne']
  apply IntermediateField.subset_adjoin
  rw [← Nat.mul_assoc]
  exact (a.dilate hp).value_generator

end BoundedForm
end OggCES.CDT.WeakFields
