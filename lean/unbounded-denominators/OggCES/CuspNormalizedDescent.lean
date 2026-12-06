module

public import OggCES.CompactPrincipalConstants
public import OggCES.FourierGalois

/-! Descent of principal divisors on the proper Fourier curve using the
unique generator normalized at the rational Tate section. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil

open FourierGalois GlobalTate NormalizedCharts OggCES.KummerGalois

section Normalization
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "F" => field k N hn
local notation "P" => fourierPrincipal k N hn
local notation "q" => InfinitySection.embedding k N hn
local instance normalizedCuspAlgebra : Algebra k F := (field k N hn).toSubalgebra.algebra

/-- The principal divisor determines a unique generator with first
nonzero Fourier coefficient one. -/
theorem unique_fourier_generator (d : Weil (model k N hn)) (hd : d ∈ (P).range) :
    ∃! f : Fˣ, P (Additive.ofMul f) = d ∧ expansionLC q f = 1 := by
  obtain ⟨g,rfl⟩ := hd
  let x := g.toMul
  let lc := expansionLC q
  have hc : P (Additive.ofMul (lc x)) = 0 := (fourierPrincipal_kernel k N hn _).mpr ⟨_,rfl⟩
  have ediv (a b : Fˣ) : P (Additive.ofMul (a/b)) = P (Additive.ofMul a) - P (Additive.ofMul b) := (P).map_sub _ _
  have h1 : lc (x/lc x) = 1 := by rw [map_div,expansionLC_idempotent,div_self']
  have h2 : P (Additive.ofMul (x/lc x)) = P g := by rw [ediv,hc,sub_zero]; rfl
  refine ⟨x/lc x,⟨h2,h1⟩,?_⟩
  intro y hy
  obtain ⟨c,ec⟩ := (fourierPrincipal_kernel k N hn (y/(x/lc x))).mp (by rw [ediv,hy.1,h2,sub_self])
  have eq := expansionLC_const q c ec
  rw [map_div,hy.2,h1,div_self'] at eq
  exact div_eq_one.mp eq.symm

end Normalization

variable (N : ℕ) (hn : N ≠ 0)
local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "P" => fourierPrincipal Constants N hn
local notation "q" => InfinitySection.embedding Constants N hn
local notation "i" => rationalInclusion Constants N hn
local instance normalizedDescentExtension : Algebra K E := (rationalInclusion Constants N hn).toAlgebra
local instance normalizedDescentConstants : Algebra Constants E := (field Constants N hn).toSubalgebra.algebra

theorem normalized_rational_generator (x : Eˣ)
    (invariant : ∀ σ : Gal(E/K), P (Additive.ofMul (Units.map σ.toMonoidHom x)) = P (Additive.ofMul x)) :
    ∃ g : Kˣ, P (Additive.ofMul (Units.map (i).toMonoidHom g)) = P (Additive.ofMul x) ∧
      expansionLC q (Units.map (i).toMonoidHom g) = 1 := by
  let : IsGalois K E := FourierGalois.isGalois_constants N hn
  let lc := expansionLC q
  let y := x / lc x
  have hc (u : Eˣ) : P (Additive.ofMul (lc u)) = 0 := (fourierPrincipal_kernel Constants N hn _).mpr ⟨_,rfl⟩
  have ediv (a b : Eˣ) : P (Additive.ofMul (a/b)) = P (Additive.ofMul a) - P (Additive.ofMul b) := (P).map_sub _ _
  have hLC : lc y = 1 := by rw [map_div,expansionLC_idempotent,div_self']
  have hd : P (Additive.ofMul y) = P (Additive.ofMul x) := by rw [ediv,hc,sub_zero]
  have unique := (unique_fourier_generator Constants N hn (P (Additive.ofMul x)) ⟨_,rfl⟩)
  have hσ (σ : Gal(E/K)) (b : Eˣ) : lc (Units.map σ.toMonoidHom b) = Units.map σ.toMonoidHom (lc b) := by
    obtain ⟨τ,ht,hq⟩ := FourierGalois.coefficients_of_automorphism N hn σ
    exact expansionLC_equivariant q σ.toRingEquiv τ.toRingEquiv ht hq b
  have fixed (σ : Gal(E/K)) : Units.map σ.toMonoidHom y = y := by
    apply unique.unique _ ⟨hd,hLC⟩
    refine ⟨?_,by rw [hσ,hLC,map_one]⟩
    change P (Additive.ofMul ((Units.map σ.toMonoidHom) (x / lc x))) = _
    rw [map_div,← hσ,ediv,hc,sub_zero,invariant]
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) y.val).mpr
    (fun σ ↦ congrArg Units.val (fixed σ))
  have nz : a ≠ 0 := fun e ↦ y.ne_zero (by simpa [e] using ha.symm)
  let b := Units.mk0 a nz
  have hb : Units.map (i).toMonoidHom b = y := Units.ext ha
  exact ⟨b,hb ▸ hd,hb ▸ hLC⟩

end OggCES.J0.CompactWeil
