import OggCES.DyadicMatrixCentralizer
import OggCES.DyadicPrimePowerInvolutions
import OggCES.DyadicCyclicTwoGroups
import OggCES.DyadicQuaternionNormalForms
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Finite two-subgroups of SL₂ over a field of odd prime order

In the nonabelian case a lift from the center of P/Z(P) determines a
cyclic centralizer of index two. Anticommuting determinant-one matrices
supply the quaternion relations. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix
open scoped MatrixGroups
variable {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]

private theorem second_center (two : IsPGroup 2 P) (nonab : ¬∀ x y : P, x*y=y*x) :
    ∃ a : P, a∉Subgroup.center P ∧ ∀ g : P, (g*a)/(a*g)∈Subgroup.center P := by
  let Z := Subgroup.center P
  have nt : Nontrivial (P ⧸ Z) := by
    apply not_subsingleton_iff_nontrivial.mp
    intro sub
    apply nonab
    intro x y
    apply Subgroup.mem_center_iff.mp _ x
    exact (QuotientGroup.eq_one_iff y).mp (sub.elim _ _ : (y:P ⧸ Z)=1)
  have cn := (two.to_quotient Z).center_nontrivial
  obtain ⟨q,hq⟩ := exists_ne (1 : Subgroup.center (P ⧸ Z))
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective Z q.val
  refine ⟨a,fun mem ↦ hq (Subtype.ext (ha.symm.trans ((QuotientGroup.eq_one_iff a).mpr mem))),?_⟩
  intro g
  apply QuotientGroup.eq_iff_div_mem.mp
  change QuotientGroup.mk' Z (g*a)=QuotientGroup.mk' Z (a*g)
  rw [map_mul,map_mul,ha]
  exact Subgroup.mem_center_iff.mp q.property _

private theorem scalar_sign (g : SL(2,ZMod p)) (s : ∃ c : ZMod p, g.val=c • 1) :
    g=1 ∨ g= -1 := by
  obtain ⟨c,hc⟩ := s
  have det := g.property
  rw [hc] at det
  have sq : c^2=1 := by simpa [Matrix.det_smul] using det
  rcases sq_eq_one_iff.mp sq with one | neg
  · left; exact Subtype.ext (by simpa [one] using hc)
  · right; exact Subtype.ext (by simpa [neg] using hc)

theorem binary_subgroup_cyclic_or_quaternion (odd : Odd p) (two : IsPGroup 2 P)
    (ρ : P →* SL(2,ZMod p)) (faithful : Function.Injective ρ) :
    IsCyclic P ∨ ∃ n : ℕ, 0<n ∧ Nonempty (QuaternionGroup n ≃* P) := by
  classical
  have ff : ∀ z : SL(2,ZMod p), z^2=1 ↔ z=1 ∨ z= -1 := by
    let T (n : ℕ) := ∀ g : SL(2,ZMod n), g^2=1 ↔ g=1 ∨ g= -1
    exact (congrArg T (pow_one p)).mp (sl_square_eq_one_iff (p:=p) (e:=1) (by decide) odd)
  have uniq (x z : P) (sx : x^2=1) (sz : z^2=1) (nx : x≠1) (nz : z≠1) : x=z := by
    have sign (t : P) (st : t^2=1) (nt : t≠1) : ρ t= -1 := by
      apply ((ff _).mp (by rw [← map_pow,st,map_one])).resolve_left
      intro h
      exact nt (faithful (h.trans ρ.map_one.symm))
    exact faithful ((sign x sx nx).trans (sign z sz nz).symm)
  by_cases ab : ∀ x y : P, x*y=y*x
  · let _ : CommGroup P := { (inferInstance : Group P) with mul_comm := ab }
    exact Or.inl (cyclic_of_unique_involution two uniq)
  right
  have sign (z : P) (hz : z∈Subgroup.center P) : ρ z=1 ∨ ρ z= -1 := by
    apply scalar_sign
    by_contra ns
    apply ab
    intro x y
    have cen (t : P) : Commute (ρ z).val (ρ t).val := by
      apply Commute.map _ SpecialLinearGroup.coeMonoidHom
      exact (show Commute z t from (Subgroup.mem_center_iff.mp hz t).symm).map ρ
    apply faithful
    simp only [map_mul]
    exact Subtype.ext (commutant_commutes ns (cen x) (cen y)).eq
  obtain ⟨a,na,moves⟩ := second_center two ab
  let C := Subgroup.centralizer ({a} : Set P)
  have ns : ¬∃ c : ZMod p, (ρ a).val=c • 1 := by
    intro s
    apply na
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply faithful
    simp only [map_mul]
    rcases scalar_sign (ρ a) s with h|h <;> simp [h]
  have comm (t : C) : Commute (ρ a).val (ρ t.val).val :=
    ((show Commute a t.val from (Subgroup.mem_centralizer_singleton_iff.mp t.property).symm).map ρ).map
      SpecialLinearGroup.coeMonoidHom
  have cab (x y : C) : x*y=y*x := by
    apply Subtype.ext
    apply faithful
    change ρ (x.val*y.val)=ρ (y.val*x.val)
    rw [map_mul,map_mul]
    exact Subtype.ext (commutant_commutes ns (comm x) (comm y)).eq
  let _ : CommGroup C := { (inferInstance : Group C) with mul_comm := cab }
  let _ : IsCyclic C := cyclic_of_unique_involution (two.to_subgroup C) (fun x z h k nx nz ↦
    Subtype.ext (uniq x.val z.val (congrArg Subtype.val h) (congrArg Subtype.val k)
      (fun e ↦ nx (Subtype.ext e)) (fun e ↦ nz (Subtype.ext e))))
  obtain ⟨y,notcomm⟩ := not_forall.mp (mt Subgroup.mem_center_iff.mpr na)
  have outside : y∉C := fun h ↦ notcomm (Subgroup.mem_centralizer_singleton_iff.mp h)
  have anti (g : P) (ng : g∉C) : ρ g*ρ a= -(ρ a*ρ g) := by
    rcases sign _ (moves g) with h|h
    · rw [map_div,div_eq_one] at h
      exact (ng (Subgroup.mem_centralizer_singleton_iff.mpr (faithful h))).elim
    · rw [map_div,map_mul,map_mul,div_eq_mul_inv,mul_inv_eq_iff_eq_mul] at h
      simpa using h
  have htwo : (2:ZMod p) ≠ 0 := by
    intro e
    have := (ZMod.add_self_eq_zero_iff_eq_zero odd (a:=1)).mp (by simpa only [one_add_one_eq_two] using e)
    exact one_ne_zero this
  have hy := anti y outside
  have flip (g : P) (ng : g∉C) : ρ (g*a*g⁻¹)= -(ρ a) := by
    rw [map_mul,map_mul,map_inv,anti g ng,neg_mul,mul_inv_cancel_right]
  have sy : ρ (y^2)= -1 := by
    rw [map_pow]
    exact square_neg_one_of_anti htwo (show ρ a*ρ y= -(ρ y*ρ a) by rw [hy,neg_neg])
  apply quaternion_equiv_of_two_cosets C y outside
  · intro z
    by_cases hz : z∈C
    · exact Or.inl hz
    right
    have prod := faithful ((flip z hz).trans (flip y outside).symm)
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    calc
      _ = y⁻¹*(z*a*z⁻¹)*z := by group
      _ = _ := by rw [prod]; group
  · intro t ht
    apply faithful
    simp only [map_mul,map_inv]
    have eqn := inverts_commutant_of_anti htwo ns hy
      ((show Commute a t⁻¹ from (Subgroup.mem_centralizer_singleton_iff.mp (C.inv_mem ht)).symm).map ρ)
    rw [map_inv,inv_inv] at eqn
    exact (mul_inv_eq_iff_eq_mul.mp eqn).symm
  · apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply faithful
    simp [sy]
  · intro eqn
    rw [eqn,map_one] at sy
    exact ZMod.ne_neg_self odd one_ne_zero (congrArg (fun g : SL(2,ZMod p) ↦ g 0 0) sy)
  · apply faithful
    rw [map_pow,sy,map_one,neg_one_sq]
  · exact uniq

end OggCES.J0.DyadicCohomology

