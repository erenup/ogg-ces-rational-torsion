import OggCES.GammaOneCuspValuationExtension
import Theorems.Thm_ValuationSubring_exists_algEquiv_forall_mem_iff_of_isGalois

/-! # Every geometric cusp of X₁(N) is obtained from a modular substitution -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier OggCES.J1.GoodHecke
open scoped MatrixGroups IntermediateField

variable (N : ℕ) [NeZero N]
local notation "K" => AlgebraicClosure ℚ
local notation "F" => x1FunctionFieldBar N
private abbrev n := (⟨N,NeZero.pos N⟩ : ℕ+)
private abbrev L := principalFixed (n N)
private abbrev H := (principalAction (n N)).range

private def inPrincipal : F →+* L N :=
  (((slashFixed (Gamma1 N)).subtype).comp (geometricEmbedding N)).codRestrict (L N) (by
    intro f g hg
    obtain ⟨a,_,c,d⟩ := Gamma_mem.mp hg
    exact (geometricEmbedding N f).property g ((Gamma1_mem N g).mpr ⟨a,d,c⟩))

private def fourierRing : ValuationSubring (L N) :=
  regularPuiseux.comap (tower.subtype.comp (L N).subtype)

private theorem over_infinity (f : F) : inPrincipal N f ∈ fourierRing N ↔ f ∈ (infinityPlace N).toValuationSubring := by
  rw [← fourierCuspPlace_one N,mem_fourierCuspPlace]
  change (geometricEmbedding N f).val.val ∈ regularPuiseux ↔ 0 ≤ (modularSlash 1 _).val.order
  rw [regular_iff,modularSlash_one]
  rfl

private theorem fixed_comes_from_jline (b : FixedPoints.subfield (H N) (L N)) :
    ∃ x : K⟮geometricJ N⟯, inPrincipal N x.val = b.val := by
  have fixed : b.val.val ∈ slashFixed ⊤ := by
    intro g _
    let a : H N := ⟨principalAction (n N) g⁻¹,g⁻¹,rfl⟩
    have e := congrArg (fun z : L N ↦ z.val) (b.property a)
    change modularSlash (g⁻¹)⁻¹ b.val.val = b.val.val at e
    simpa only [inv_inv] using e
  have above : b.val.val.val ∈ algebraicJField := levelOne_fixed_field ▸ ⟨b.val.val,fixed,rfl⟩
  rw [← geometric_jline_image N] at above
  obtain ⟨x,hx,eqn⟩ := above
  refine ⟨⟨x,hx⟩,Subtype.ext (Subtype.ext ?_)⟩
  change (modularSlash 1 (geometricEmbedding N x).val).val = b.val.val.val at eqn
  rwa [modularSlash_one] at eqn

/-- The SL₂(ℤ) Fourier cusp map covers all poles of j on the geometric
function field of X₁(N), at every positive level. -/
theorem exists_fourierCuspPlace (v : GeometricPlace N) (pole : v.ord (geometricJ N) < 0) :
    ∃ g : SL(2,ℤ), fourierCuspPlace N g = v := by
  classical
  let B := FixedPoints.subfield (H N) (L N)
  let O := fourierRing N
  let O₀ := O.comap (algebraMap B (L N))
  obtain ⟨V,restricts⟩ := exists_valuation_extension_map (inPrincipal N) v.toValuationSubring
  have trans : Transcendental K (geometricJ N) :=
    (transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      K (Gamma1 N) (by rw [Gamma1_mem]; simp [ModularGroup.T]) (geometricJ N) rfl).1
  have agree (b : B) : algebraMap B (L N) b ∈ V ↔ b ∈ O₀ := by
    obtain ⟨x,hx⟩ := fixed_comes_from_jline N b
    change b.val ∈ V ↔ b.val ∈ O
    rw [← hx,restricts,over_infinity]
    exact same_on_coordinate_at_poles _ trans v (infinityPlace N) pole (infinity_pole N) x
  let : Finite (H N) := principalAction_finite (n N)
  let : Fintype (H N) := Fintype.ofFinite _
  obtain ⟨σ,conj⟩ := ValuationSubring.exists_algEquiv_forall_mem_iff_of_isGalois
    O₀ V O agree (fun _ ↦ Iff.rfl)
  obtain ⟨a,ea⟩ := FixedPoints.toAlgAut_surjective (H N) (L N) σ
  obtain ⟨g,hg⟩ := a.property
  refine ⟨g⁻¹,Place.ext ?_⟩
  ext x
  rw [mem_fourierCuspPlace]
  have orbit : σ (inPrincipal N x) = principalAction (n N) g (inPrincipal N x) := by
    rw [hg,← ea]
    rfl
  have h := (conj (inPrincipal N x)).trans (restricts x)
  rw [orbit] at h
  exact (regular_iff (cuspExpansion N g⁻¹ x)).symm.trans h

end OggCES.J1.Cuspidal

