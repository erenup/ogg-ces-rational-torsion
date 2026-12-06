module

public import OggCES.CDTMennickeCentrality
public import Mathlib.GroupTheory.IsPerfect

/-! Ihara independence for perfect finite monodromy, and the surviving
abelian obstruction for arbitrary finite monodromy. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Ihara
open OggCES.J0 Matrix CongruenceSubgroup Monoid OggCES.CDT.Mennicke
open scoped MatrixGroups

/-- Every finite image of a principal S-arithmetic group maps a sufficiently
deep congruence subgroup into its center. -/
theorem finite_quotient_central_level {p N : ℕ} [Fact p.Prime] (hN : p.Coprime N)
    {B : Type*} [Group B] [Finite B] (φ : (arithmeticReduction hN).ker →* B)
    (surj : Function.Surjective φ) :
    ∃ m : ℕ, 0 < m ∧ ∃ hm : p.Coprime m, ∀ x : (arithmeticReduction hN).ker,
      arithmeticReduction hm x.val = 1 → φ x ∈ Subgroup.center B := by
  have prime : p.Prime := Fact.out
  let _ : NeZero N := ⟨fun e ↦ prime.coprime_iff_not_dvd.mp hN (e ▸ dvd_zero _)⟩
  let A := (arithmeticReduction hN).ker
  let K := φ.ker.map A.subtype
  let _ : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by
    rw [show K.index = _ from Subgroup.index_map_subtype φ.ker]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite)
  obtain ⟨m,hm,cp,inc⟩ := exists_elementary_level prime K
  refine ⟨m,hm,cp,?_⟩
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  rintro b
  obtain ⟨y,rfl⟩ := surj b
  have cent := principal_image_central cp (show symbol p m x.val ∈ (arithmeticReduction cp).ker.map (symbol p m) from ⟨x.val,hx,rfl⟩)
  have comm := Subgroup.mem_center_iff.mp cent (symbol p m y.val)
  have kill : y.val*x.val*y.val⁻¹*x.val⁻¹ ∈ elem p m := by
    apply (QuotientGroup.eq_one_iff _).mp
    change symbol p m (y.val*x.val*y.val⁻¹*x.val⁻¹) = 1
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,comm,mul_inv_cancel_right,mul_inv_cancel]
  obtain ⟨a,ha,eqn⟩ := inc kill
  have eq' : a = y*x*y⁻¹*x⁻¹ := Subtype.ext eqn
  have killed : φ (y*x*y⁻¹*x⁻¹) = 1 := eq' ▸ ha
  rwa [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at killed

/-- A failed pair of degeneracies admits compatible surjective maps to
the same nontrivial abelian quotient. -/
theorem abelian_edge_characters {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma N) (hn : cuspWidth H ∣ N)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma N →* Q) (hf : Function.Surjective f)
    (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (failure : ¬ Function.Surjective ((f.comp (vertexMap (p := p) false)).prod
      (f.comp (vertexMap (p := p) true)))) :
    ∃ (D : Subgroup Q) (_ : D.Normal), Nontrivial (Q ⧸ D) ∧ IsMulCommutative (Q ⧸ D) ∧
      ∃ π : Bool → Q →* Q ⧸ D, (∀ i, Function.Surjective (π i)) ∧
        ∀ w : edge N p, π false (f (vertexMap false w))=π true (f (vertexMap true w)) := by
  obtain ⟨D,normal,ntr,π,φ,hs,legs⟩ := arithmetic_obstruction hp hH hn f hf hk failure
  obtain ⟨m,mp,cp,center⟩ := finite_quotient_central_level _ φ hs
  let ψ := (π false).comp f
  let K := ((Subgroup.center (Q ⧸ D)).comap ψ).map (Gamma N).subtype
  have hHK : H ≤ K := by
    intro x hx
    refine ⟨⟨x,hH hx⟩,?_,rfl⟩
    change π false (f _) ∈ Subgroup.center _
    rw [hk ⟨x,hx⟩,map_one]
    exact Subgroup.one_mem _
  have cond : Gamma (N*m) ≤ K := by
    intro a ha
    let g : Gamma N := ⟨a,TraceCongruence.gamma_anti (dvd_mul_right N m) ha⟩
    have gm := TraceCongruence.gamma_anti (dvd_mul_left m N) ha
    let w : amalgam N p := PushoutI.of false g
    let b := arithmeticAmalgamEquiv hp w
    have val : b.val = arithmeticVertex N p false g :=
      DFunLike.congr_fun (arithmeticRealization_vertex N p (Fact.out : p.Prime).ne_zero false) g
    have red : arithmeticReduction cp b.val = reduction m a := by
      rw [val]
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change reduceAway cp (a i j : localized p) = (a i j : ZMod m)
      exact map_intCast _ _
    have he := center b (red.trans (Gamma_mem'.mp gm))
    have restrict : φ b = ψ g := DFunLike.congr_fun (legs false).2 g
    exact ⟨g,show ψ g ∈ Subgroup.center _ from restrict ▸ he,rfl⟩
  have pos : 0 < N := Nat.pos_of_ne_zero fun z ↦ hp (z ▸ dvd_zero _)
  have all := wohlfahrt_criterion K (Nat.mul_pos pos mp) cond ((width_anti hHK).trans hn)
  refine ⟨D,normal,ntr,⟨⟨?_⟩⟩,π,fun i ↦ (legs i).1,?_⟩
  swap
  · intro w
    have l := DFunLike.congr_fun (legs false).2 (vertexMap false w)
    have r := DFunLike.congr_fun (legs true).2 (vertexMap true w)
    simp only [MonoidHom.comp_apply,PushoutI.of_apply_eq_base] at l r
    exact l.symm.trans r
  intro a b
  obtain ⟨g,rfl⟩ := (legs false).1.comp hf b
  obtain ⟨g',ht,eqn⟩ := all g.property
  have e : g' = g := Subtype.ext eqn
  have central : ψ g ∈ Subgroup.center (Q ⧸ D) := e ▸ ht
  exact Subgroup.mem_center_iff.mp central a

/-- If the pair of degeneracies fails to be jointly onto a finite monodromy
group, that group has a nontrivial abelian quotient. -/
theorem abelian_obstruction {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma N) (hn : cuspWidth H ∣ N)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma N →* Q) (hf : Function.Surjective f)
    (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (failure : ¬ Function.Surjective ((f.comp (vertexMap (p := p) false)).prod
      (f.comp (vertexMap (p := p) true)))) :
    ∃ (D : Subgroup Q) (_ : D.Normal), Nontrivial (Q ⧸ D) ∧ IsMulCommutative (Q ⧸ D) := by
  obtain ⟨D,normal,ntr,comm,_⟩ := abelian_edge_characters hp hH hn f hf hk failure
  exact ⟨D,normal,ntr,comm⟩

/-- Unconditional prime-dilation independence for every perfect finite
monodromy quotient in the Ihara diagram. -/
theorem joint_surjective_of_perfect {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma N) (hn : cuspWidth H ∣ N)
    {Q : Type*} [Group Q] [Finite Q] [Group.IsPerfect Q]
    (f : Gamma N →* Q) (hf : Function.Surjective f) (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1) :
    Function.Surjective ((f.comp (vertexMap (p := p) false)).prod (f.comp (vertexMap (p := p) true))) := by
  by_contra failure
  obtain ⟨D,_,_,comm⟩ := abelian_obstruction hp hH hn f hf hk failure
  exact Group.IsPerfect.not_isMulCommutative (Q ⧸ D) comm

end OggCES.CDT.Ihara
