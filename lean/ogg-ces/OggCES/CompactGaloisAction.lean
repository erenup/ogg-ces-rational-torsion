import OggCES.CompactChartGalois

/-! The Galois action on the closed points of the complete normalization
and on its actual Weil divisors. -/

section
noncomputable section
namespace OggCES.J0.CompactGalois
open AlgebraicGeometry NormalizedCharts GlobalTate CompactWeil CompactChart FourierGalois
open IsDedekindDomain
variable (N : ℕ) (hn : N≠0)
local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "Y" => model Constants N hn
local notation "P" => closedPoints (model Constants N hn)
attribute [local instance] CompactChart.fieldAlgebra
set_option backward.isDefEq.respectTransparency false
private abbrev actU {K₁ L₁ : Type*} [Field K₁] [Field L₁] [Algebra K₁ L₁]
    (g : Gal(L₁/K₁)) (u : L₁ˣ) : L₁ˣ := Units.map g.toMonoidHom u

theorem conjugate_exists (σ : Gal(E/K)) (y : P) :
    ∃ t : P, ∀ u : Eˣ, fourierPrincipal Constants N hn (Additive.ofMul (actU σ u)) t =
      fourierPrincipal Constants N hn (Additive.ofMul u) y := by
  obtain ⟨s,w,rfl⟩ := cover Constants N hn y
  exact ⟨point s Constants N hn (chartPerm s N hn σ w),chart_orders s N hn σ w⟩

def conjugate (σ : Gal(E/K)) (y : P) : P := (conjugate_exists N hn σ y).choose

theorem conjugate_order (σ : Gal(E/K)) (y : P) (u : Eˣ) :
    fourierPrincipal Constants N hn (Additive.ofMul (actU σ u)) (conjugate N hn σ y) =
      fourierPrincipal Constants N hn (Additive.ofMul u) y :=
  (conjugate_exists N hn σ y).choose_spec u

theorem conjugate_chart (s : Bool) (σ : Gal(E/K)) (w : HeightOneSpectrum (ring s Constants N hn)) :
    conjugate N hn σ (point s Constants N hn w) = point s Constants N hn (chartPerm s N hn σ w) := by
  apply point_ext_orders _ _ _
  intro t
  let u := actU σ.symm t
  have e : actU σ u = t := Units.ext (σ.apply_symm_apply t.val)
  rw [← e,conjugate_order]
  exact (chart_orders s N hn σ w u).symm

@[instance_reducible] def pointAction : MulAction Gal(E/K) P where
  smul := conjugate N hn
  one_smul y := by
    apply point_ext_orders
    intro u
    exact conjugate_order N hn 1 y u
  mul_smul σ τ y := by
    apply point_ext_orders
    intro t
    let u := actU (σ*τ).symm t
    have e : actU (σ*τ) u = t := Units.ext ((σ*τ).apply_symm_apply t.val)
    rw [← e]
    exact (conjugate_order N hn (σ*τ) y u).trans
      ((conjugate_order N hn σ (conjugate N hn τ y) (actU τ u)).trans (conjugate_order N hn τ y u)).symm

attribute [local instance] pointAction
@[instance_reducible] def onDivisors (Γ X : Type) [Group Γ] [MulAction Γ X] :
    DistribMulAction Γ (X →₀ ℤ) where
  smul σ := Finsupp.equivMapDomain (MulAction.toPerm σ)
  one_smul d := by ext x; change d ((1 : Γ)⁻¹ • x) = d x; rw [inv_one,one_smul]
  mul_smul σ τ d := by
    ext x
    change d ((σ*τ)⁻¹ • x) = d (τ⁻¹ • σ⁻¹ • x)
    rw [mul_inv_rev,mul_smul]
  smul_zero _ := Finsupp.equivMapDomain_zero
  smul_add _ _ _ := by ext x; rfl

@[instance_reducible] def divisorAction : DistribMulAction Gal(E/K) (Weil Y) := onDivisors Gal(E/K) P

attribute [local instance] divisorAction
theorem principal_equivariant (σ : Gal(E/K)) (u : Eˣ) :
    fourierPrincipal Constants N hn (Additive.ofMul (actU σ u)) =
      σ • fourierPrincipal Constants N hn (Additive.ofMul u) := by
  ext x
  obtain ⟨y,rfl⟩ := MulAction.surjective σ x
  let d := fourierPrincipal Constants N hn (Additive.ofMul u)
  have h : (σ • d) (σ • y) = d y := congrArg d ((MulAction.toPerm σ).symm_apply_apply y)
  exact (conjugate_order N hn σ y u).trans h.symm

theorem projection_conjugate (σ : Gal(E/K)) (y : P) :
    closedProjection Constants N hn (σ • y)=closedProjection Constants N hn y := by
  apply point_ext_orders
  intro u
  let incl := rationalInclusion Constants N hn
  let v := Units.map incl.toMonoidHom u
  have fix : actU σ v = v := Units.ext (σ.commutes u.val)
  have h := (extends_iff_pullback_eq N hn _ _).mp (extends_principal N hn u)
  have eq := conjugate_order N hn σ y v
  rw [fix] at eq
  change fourierPrincipal ℚ N hn (Additive.ofMul u) (closedProjection Constants N hn (conjugate N hn σ y)) =
    fourierPrincipal ℚ N hn (Additive.ofMul u) (closedProjection Constants N hn y)
  change pullback Constants N hn (fourierPrincipal ℚ N hn (Additive.ofMul u)) =
    fourierPrincipal Constants N hn (Additive.ofMul v) at h
  rw [← h] at eq
  exact eq

end OggCES.J0.CompactGalois
