import OggCES.CompactForgetfulNorm
import OggCES.CompactFieldPullback
import OggCES.RationalLevelInduction

/-! The compact divisor correspondence given by the ramification-weighted
second degeneracy pullback and residue-degree-weighted first degeneracy norm. -/

section
noncomputable section
namespace OggCES.J0.CompactHecke
open AlgebraicGeometry GlobalTate NormalizedCharts CompactWeil IsDedekindDomain
open scoped Polynomial
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 1600
local instance (L : ℕ) (hl : L≠0) : Algebra ℚ (field ℚ L hl) := (field ℚ L hl).toSubalgebra.algebra
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower GlobalTate.finiteField GlobalTate.separable
variable {M N : ℕ} (hm : M≠0) (hn : N≠0)
local notation "Km" => field ℚ M hm
local notation "Kn" => field ℚ N hn
local notation "Rm" => affineRing ℚ M hm
local notation "Rn" => affineRing ℚ N hn
local notation "Sm" => reciprocalChart ℚ M hm
local notation "Sn" => reciprocalChart ℚ N hn
local notation "Cm" => model ℚ M hm
local notation "Cn" => model ℚ N hn
local instance (L : ℕ) (hl : L≠0) : IsDedekindDomain (reciprocalChart ℚ L hl) :=
  chart_dedekind ℚ L hl _ fun h ↦ parameter_transcendental ℚ L hl (IsAlgebraic.inv_iff.mp h)
attribute [local instance] CompactWeil.reciprocal_fraction_all

def assemble (a : ℕ) (ha : a≠0) :
    ((HeightOneSpectrum (affineRing ℚ a ha) →₀ ℤ) × (HeightOneSpectrum (reciprocalChart ℚ a ha) →₀ ℤ)) →+
      Weil (model ℚ a ha) := by
  classical
  let f := Finsupp.embDomain.addMonoidHom (M:=ℤ) (finitePoint ℚ a ha)
  let b := (Finsupp.embDomain.addMonoidHom (M:=ℤ) (inversePoint ℚ a ha)).comp
    (Finsupp.filterAddHom (fun v : HeightOneSpectrum (reciprocalChart ℚ a ha) ↦
      normalizedCoordinate ℚ (parameter ℚ a ha)⁻¹ ∈ v.asIdeal))
  exact f.coprod b

theorem assemble_restrictions (D : Weil Cm) :
    assemble M hm (restrict ℚ M hm D,inverseRestrict ℚ M hm D) = D := (decompose ℚ M hm D).symm

theorem finite_principal (u : Knˣ) :
    restrict ℚ N hn (fourierPrincipal ℚ N hn (Additive.ofMul u)) =
      NormPushforward.principal (R:=Rn) u.val u.ne_zero :=
  Finsupp.ext fun v ↦ fourierPrincipal_finite ℚ N hn u v

theorem inverse_principal (u : Knˣ) :
    inverseRestrict ℚ N hn (fourierPrincipal ℚ N hn (Additive.ofMul u)) =
      NormPushforward.principal (R:=Sn) u.val u.ne_zero :=
  Finsupp.ext fun v ↦ fourierPrincipal_inverse ℚ N hn u v

variable (h : M∣N)

def push : Weil Cn →+ Weil Cm :=
  letI : Fact (M∣N) := ⟨h⟩
  (assemble M hm).comp
    (((AffineHecke.pushDivisor hm hn h).comp (restrict ℚ N hn)).prod
      ((CompactForgetful.inversePush hm hn).comp (inverseRestrict ℚ N hn)))

theorem push_principal (u : Knˣ) :
    push hm hn h (fourierPrincipal ℚ N hn (Additive.ofMul u)) =
      fourierPrincipal ℚ M hm (Additive.ofMul (CompactForgetful.unitNorm (Forgetful.inclusion hm hn h) u)) := by
  let : Fact (M∣N) := ⟨h⟩
  let i := Forgetful.inclusion hm hn h
  let f := (Forgetful.affineInclusion hm hn h).toRingHom
  have sq : (algebraMap Rn Kn).comp f = i.comp (algebraMap Rm Km) := RingHom.ext fun _ ↦ rfl
  have ff : i.Finite := (Forgetful.finite_separable hm hn h).1
  let : CharZero Rm := charZero_of_injective_ringHom (f := (algebraMap ℚ[X] Rm).comp Polynomial.C)
    (((algebraMap ℚ[X] Rm).comp Polynomial.C).injective)
  have e := CompactForgetful.chart_norm (R:=Rm) (S:=Rn) (K:=Km) (L:=Kn) f i
    (Forgetful.finite_integral hm hn h).1 ff sq u
  let U := CompactForgetful.unitNorm i u
  let D := fourierPrincipal ℚ M hm (Additive.ofMul U)
  change assemble M hm (_,_) = D
  rw [← assemble_restrictions hm D]
  apply congrArg (assemble M hm)
  apply Prod.ext
  · change AffineHecke.pushDivisor hm hn h (restrict ℚ N hn _) = restrict ℚ M hm _
    rw [finite_principal,finite_principal]
    exact e.symm
  · change CompactForgetful.inversePush hm hn (inverseRestrict ℚ N hn _) = inverseRestrict ℚ M hm _
    rw [inverse_principal,inverse_principal]
    exact (CompactForgetful.inverse_norm hm hn u).symm

variable {r : ℕ} (hr : r≠0)
local notation "big" => Nat.mul_ne_zero hr hn

def dilatePull : Weil Cn →+ Weil (model ℚ (r*N) big) :=
  CompactFieldPullback.pull hn big (Degeneracy.inclusion hn big hr (dvd_refl _))
    (Degeneracy.finite_separable hn big hr (dvd_refl _)).1

def onDivisors : Weil Cn →+ Weil Cn :=
  (push hn big (dvd_mul_left N r)).comp (dilatePull hn hr)

theorem principal_correspondence (f : IntegralFourier.Functions N) :
    onDivisors hn hr (RationalLevel.principal (Nat.pos_of_ne_zero hn) f) =
      RationalLevel.principal (Nat.pos_of_ne_zero hn) (AffineHecke.onFunctions N r hn hr f) := by
  let u := Units.map (FourierDivisor.functionHom hn).toMonoidHom f.toMul
  let d := Degeneracy.inclusion hn big hr (dvd_refl _)
  let i := Forgetful.inclusion hn big (dvd_mul_left N r)
  have p := CompactFieldPullback.pull_principal hn big d (Degeneracy.finite_separable hn big hr (dvd_refl _)).1 u
  unfold onDivisors dilatePull
  rw [AddMonoidHom.comp_apply]
  change push hn big (dvd_mul_left N r) (CompactFieldPullback.pull hn big d _ (fourierPrincipal ℚ N hn (Additive.ofMul u))) = _
  rw [p,push_principal]
  apply congrArg (fun a : (field ℚ N hn)ˣ ↦ fourierPrincipal ℚ N hn (Additive.ofMul a))
  apply Units.ext
  change (CompactForgetful.unitNorm i (Units.map d.toMonoidHom u)).val = _
  let := i.toAlgebra
  change Algebra.norm (field ℚ N hn) (d u.val) = (Degeneracy.fourierEquiv hn) ((Degeneracy.fourierEquiv hn).symm _)
  rw [RingEquiv.apply_symm_apply]
  apply congrArg (Algebra.norm (field ℚ N hn))
  exact Degeneracy.inclusion_function hn big hr (dvd_refl _) f.toMul.val

/-- Discarding the boundary after assembling the two charts recovers the
entire finite-chart component. -/
theorem restrict_assemble (D : HeightOneSpectrum Rn →₀ ℤ) (E : HeightOneSpectrum Sn →₀ ℤ) :
    restrict ℚ N hn (assemble N hn (D,E))=D := by
  classical
  ext w
  let z := normalizedCoordinate ℚ (parameter ℚ N hn)⁻¹
  let b := E.filter fun t : HeightOneSpectrum Sn ↦ z ∈ t.asIdeal
  let x := finitePoint ℚ N hn w
  change (Finsupp.embDomain (finitePoint ℚ N hn) D + Finsupp.embDomain (inversePoint ℚ N hn) b) x = D w
  rw [Finsupp.add_apply,show Finsupp.embDomain (finitePoint ℚ N hn) D x=D w from
    Finsupp.embDomain_apply_self _ _ _,add_eq_left]
  by_cases hi : x∈Set.range (inversePoint ℚ N hn)
  · obtain ⟨v,eqn⟩ := hi
    have inside := (in_finite_chart_iff ℚ N hn x).mp ⟨w,rfl⟩
    have nz : z ∉ v.asIdeal := fun h ↦ ((boundary_iff ℚ N hn v).mpr h) (eqn ▸ inside)
    rw [← eqn,Finsupp.embDomain_apply_self]
    exact Finsupp.filter_apply_neg _ _ nz
  · exact Finsupp.embDomain_of_notMem_range _ _ _ hi

theorem restrict_push (D : Weil Cn) :
    restrict ℚ M hm (push hm hn h D) = AffineHecke.pushDivisor hm hn h (restrict ℚ N hn D) := by
  exact restrict_assemble hm _ _

/-- The valuation-theoretic compact pullback has exactly the original
Dedekind contraction and ramification index on the finite chart. -/
theorem restrict_dilatePull (D : Weil Cn) :
    restrict ℚ (r*N) big (dilatePull hn hr D)=Degeneracy.pullDivisor hn big hr (dvd_refl _) (restrict ℚ N hn D) := by
  ext w
  let i := Degeneracy.inclusion hn big hr (dvd_refl _)
  let ff : i.Finite := (Degeneracy.finite_separable hn big hr (dvd_refl _)).1
  let P := finitePoint ℚ N hn (Degeneracy.point hn big hr (dvd_refl _) w)
  let Q := finitePoint ℚ (r*N) big w
  let e : ℤ := Degeneracy.ramification hn big hr (dvd_refl _) w
  have orders (u : Knˣ) :
      fourierPrincipal ℚ (r*N) big (Additive.ofMul (Units.map i.toMonoidHom u)) Q =
      e * fourierPrincipal ℚ N hn (Additive.ofMul u) P :=
    (fourierPrincipal_finite ℚ (r*N) big _ w).trans ((Degeneracy.pull_order hn big hr (dvd_refl _) w u.val).trans
      (congrArg (e * ·) (fourierPrincipal_finite ℚ N hn u _).symm))
  have pos : 0<e := by
    have nonneg : 0≤e := Int.natCast_nonneg _
    by_contra! le
    have zero : e=0 := le_antisymm le nonneg
    obtain ⟨u,hu⟩ := CompactPlaces.point_uniformizer hn (CompactFieldPullback.image hn big i ff Q)
    have falseEq := (CompactFieldPullback.image_order hn big i ff Q u).symm.trans (orders u)
    rw [hu,mul_one,zero,zero_mul] at falseEq
    exact (CompactFieldPullback.index_positive hn big i ff Q).ne' falseEq
  obtain ⟨center,index⟩ := CompactFieldPullback.unique_image_index hn big i ff Q P e pos orders
  change CompactFieldPullback.index hn big i ff Q * D (CompactFieldPullback.image hn big i ff Q) = e * D P
  rw [center,index]

theorem restrict_onDivisors (D : Weil Cn) :
    restrict ℚ N hn (onDivisors hn hr D) = AffineHecke.onDivisors N r hn hr (restrict ℚ N hn D) := by
  unfold onDivisors AffineHecke.onDivisors
  rw [AddMonoidHom.comp_apply,restrict_push,restrict_dilatePull]
  rfl

/-- The actual complete correspondence preserves the rational cusp
divisor subgroup for every positive degeneracy index. -/
theorem preserves_boundary (D : Weil Cn) (zero : restrict ℚ N hn D=0) :
    restrict ℚ N hn (onDivisors hn hr D)=0 := by
  rw [restrict_onDivisors,zero,map_zero]

end OggCES.J0.CompactHecke
