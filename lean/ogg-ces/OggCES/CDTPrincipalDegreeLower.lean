import OggCES.CDTPrincipalRationalDescent
import OggCES.CDTPrincipalActionKernel
import OggCES.PrincipalLevelIndex

/-! A uniform cubic lower bound on the actual rational principal congruence
modular-function degree over the rational lambda field. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 CongruenceFourier CongruenceSubgroup
open scoped MatrixGroups

attribute [local instance 2000] mModule

private theorem inclusion_on_constants {F : Type*} [Field F] (K S : Subfield F)
    (A : IntermediateField K F) (h : A.toSubfield ≤ S) (c : K) :
    ((A.val.toRingHom.codRestrict S (fun x ↦ h x.property) (algebraMap K A c)) : F) = c.val := rfl

private def embeddingOverConstants {F : Type*} [Field F] (K S : Subfield F)
    (A : IntermediateField K F) (i : A →+* S) (g : S ≃+* S)
    (fix : ∀ c : K, (g (i (algebraMap K A c))).val = c.val) : A →ₐ[K] F where
  toRingHom := S.subtype.comp (g.toRingHom.comp i)
  commutes' := fix

def rationalPrincipalToTower {N : ℕ} (hn : 0<N) : M N →+* tower :=
  (M N).val.toRingHom.codRestrict tower fun x ↦ M_le_tower hn x.property

/-- Modular substitutions in Γ(2) give embeddings over the rational lambda field.
Their images may have algebraic Fourier coefficients at the selected cusp. -/
def modularEmbedding {N : ℕ} (hn : 0<N) (g : Gamma 2) : M N →ₐ[base] PuiseuxAmbient :=
  embeddingOverConstants base tower (M N) (rationalPrincipalToTower hn) (modularGroupAction g.val) fun c ↦ by
    have h := (lambda_in_congruence 1 c.property).1
    obtain ⟨x,hx,eqn⟩ := h
    change x.val=c.val at eqn
    have v : rationalPrincipalToTower hn (algebraMap base (M N) c) = x :=
      Subtype.ext ((inclusion_on_constants base tower (M N) (M_le_tower hn) c).trans eqn.symm)
    change ((modularGroupAction g.val) _).val = c.val
    rw [v]
    have hg : g.val⁻¹ ∈ Gamma (2*1) := by simp
    exact (congrArg Subtype.val (hx _ hg)).trans eqn

/-- The only collisions of these embeddings reduce to a global sign modulo N. -/
theorem sign_of_equal_embeddings {N : ℕ} (hn : 0<N) (g h : Gamma 2)
    (eqn : modularEmbedding hn g = modularEmbedding hn h) :
    reduceSL N (h.val⁻¹*g.val) = 1 ∨ reduceSL N (h.val⁻¹*g.val) = -1 := by
  let t := h.val⁻¹*g.val
  let D := (modularGroupAction t).toRingHom.eqLocusField (RingHom.id tower)
  apply sign_of_trivial_principal_action hn
  intro x hx
  have cover : principalAmbient ⟨2*N,by positivity⟩ ≤ D.map tower.subtype := by
    rw [principal_rational_descent hn]
    apply Subfield.closure_le.mpr
    rintro z (⟨c,rfl⟩|hz)
    · exact ⟨(constantGenerator c).value,constant_mem_levelOne c _ trivial,constantGenerator_val c⟩
    · let v : M N := ⟨z,hz⟩
      let y := rationalPrincipalToTower hn v
      refine ⟨y,?_,rfl⟩
      change modularGroupAction t y = y
      have rel : modularGroupAction g.val y = modularGroupAction h.val y := Subtype.ext (AlgHom.congr_fun eqn v)
      change modularGroupAction (h.val⁻¹*g.val) y = y
      rw [map_mul]
      change modularGroupAction h.val⁻¹ (modularGroupAction g.val y) = y
      rw [rel]
      change (modularGroupAction h.val⁻¹ * modularGroupAction h.val) y = y
      rw [← map_mul,inv_mul_cancel,map_one]; rfl
  obtain ⟨y,hy,ey⟩ := cover (show x.val ∈ principalAmbient _ from ⟨x,hx,rfl⟩)
  exact (Subtype.ext ey : y=x) ▸ hy

/-- Counting the real principal-field embeddings. The constant consists of
the index of Γ(2) and the two central signs, independently of the level. -/
theorem principal_index_le_degree {N : ℕ} (hn : 0<N) [FiniteDimensional base (M N)] :
    (Gamma N).index ≤ 2 * (Gamma 2).index * Module.finrank base (M N) := by
  classical
  let _ : NeZero N := ⟨hn.ne'⟩
  let ρ := reduceSL N
  let E := Set.range (modularEmbedding hn)
  let rep (e : E) := e.property.choose
  let sign (b : Bool) : SL(2,ℤ) := if b then -1 else 1
  let enum (v : (SL(2,ℤ) ⧸ Gamma 2) × E × Bool) : ρ.range :=
    ⟨ρ (v.1.out*(rep v.2.1).val*sign v.2.2),_,rfl⟩
  have surj : Function.Surjective enum := by
    rintro ⟨_,g,rfl⟩
    let c : SL(2,ℤ) ⧸ Gamma 2 := QuotientGroup.mk g
    let h : Gamma 2 := ⟨c.out⁻¹*g,QuotientGroup.eq.mp (QuotientGroup.out_eq' c)⟩
    let e : E := ⟨modularEmbedding hn h,h,rfl⟩
    have eqn : modularEmbedding hn h = modularEmbedding hn (rep e) := e.property.choose_spec.symm
    have rel := sign_of_equal_embeddings hn h (rep e) eqn
    have ident : c.out * h.val = g := mul_inv_cancel_left _ _
    rcases rel with pl|mi
    · refine ⟨⟨c,e,false⟩,Subtype.ext ?_⟩
      change ρ (c.out*(rep e).val*1) = ρ g
      rw [← ident,mul_one,map_mul,map_mul]
      apply congrArg (ρ c.out * ·)
      exact inv_mul_eq_one.mp (by simpa only [map_mul,map_inv] using pl)
    · refine ⟨⟨c,e,true⟩,Subtype.ext ?_⟩
      change ρ (c.out*(rep e).val*(-1)) = ρ g
      rw [← ident,mul_assoc]
      simp only [map_mul]
      apply congrArg (ρ c.out * ·)
      rw [show ρ (-1) = -1 from by apply Subtype.ext; ext i j; simp [ρ,reduceSL]]
      have em : (ρ (rep e).val)⁻¹ * ρ h.val = -1 := by simpa only [map_mul,map_inv] using mi
      exact (inv_mul_eq_iff_eq_mul.mp em).symm
  have count := Nat.card_le_card_of_surjective enum surj
  have eb : Nat.card E ≤ Module.finrank base (M N) := (Nat.card_le_card_of_injective _
      (Subtype.val_injective (p:=fun x ↦ x ∈ Set.range (modularEmbedding hn)))).trans
    (card_algHom_le_finrank base (M N) PuiseuxAmbient)
  rw [Nat.card_prod,Nat.card_prod,show Nat.card Bool = 2 from by rw [Nat.card_eq_fintype_card]; decide] at count
  change ρ.ker.index ≤ _
  rw [Subgroup.index_ker]
  change Nat.card ρ.range ≤ (Gamma 2).index * (Nat.card E * 2) at count
  calc
    _ ≤ (Gamma 2).index * (Nat.card E * 2) := count
    _ = (2 * (Gamma 2).index) * Nat.card E := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ eb

theorem principal_degree_cubic {N : ℕ} (hn : 0<N) [FiniteDimensional base (M N)] :
    N^3 ≤ (8 * (Gamma 2).index) * Module.finrank base (M N) := by
  calc
    _ ≤ 4 * (Gamma N).index := principal_index_cubic N hn
    _ ≤ 4 * (2*(Gamma 2).index * Module.finrank base (M N)) := Nat.mul_le_mul_left _ (principal_index_le_degree hn)
    _ = _ := by ring

end OggCES.CDT.WeakFields
