module

public import OggCES.CDTMennickeElementary

/-! Surjectivity of the transition maps between the relative congruence
quotients over ℤ[1/p], using the integral Wohlfahrt theorem on both vertices. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Mennicke
open Matrix CongruenceSubgroup ModularGroup OggCES.CDT.Ihara
open scoped MatrixGroups

private theorem vertex_restrict (n p : ℕ) (i : Bool) (g : Gamma n) :
    fullVertex p i g.val = arithmeticVertex n p i g := by cases i <;> rfl

private theorem vertex_parabolic (m p : ℕ) (i : Bool) : fullVertex p i (T^m) ∈ elem p m := by
  let u (i : Bool) : localized p := if i then (↑(localPrime p)⁻¹:localized p) else 1
  have e : fullVertex p i (T^m) = unip ((m:localized p)*u i) := by
    apply Matrix.SpecialLinearGroup.ext
    intro j k
    cases i with
    | false =>
      change ((T^m) j k : localized p) = (unip ((m:localized p)*1)) j k
      rw [← zpow_natCast,coe_T_zpow]
      fin_cases j <;> fin_cases k <;> simp [unip]
    | true =>
      change !![((T^m) 0 0:localized p),u true*((T^m) 0 1:localized p);
        (localPrime p:localized p)*((T^m) 1 0:localized p),((T^m) 1 1:localized p)] j k = _
      rw [← zpow_natCast,coe_T_zpow]
      fin_cases j <;> fin_cases k <;> simp [unip,u,mul_comm]
  exact e ▸ upper_mem p m _

/-- Every matrix in the principal subgroup of level m is a product of an
element of the relative elementary subgroup of level m and a matrix of the
chosen deeper principal level. The estimate holds for any positive level n
prime to p. -/
theorem principal_le_elementary_sup {m n p : ℕ} [Fact p.Prime] (hm : p.Coprime m)
    (hn : p.Coprime n) (npos : 0 < n) :
    (arithmeticReduction hm).ker ≤ (elem p m) ⊔ (arithmeticReduction hn).ker := by
  have prime : p.Prime := Fact.out
  have mp := prime.coprime_iff_not_dvd.mp hm
  have np := prime.coprime_iff_not_dvd.mp hn
  let H := (elem p m) ⊔ (arithmeticReduction hn).ker
  have lift (i : Bool) : Gamma m ≤ H.comap (fullVertex p i) := by
    apply wohlfahrt_criterion _ npos
    · intro g hg
      apply (le_sup_right : (arithmeticReduction hn).ker ≤ H)
      let x : Gamma n := ⟨g,hg⟩
      rw [← show x.val = g from rfl,vertex_restrict]
      exact arithmetic_range_eq_ker np ▸
        ⟨Monoid.PushoutI.of i x, DFunLike.congr_fun (arithmeticRealization_vertex n p prime.ne_zero i) x⟩
    · apply (width_dvd_iff _ _).mpr
      intro g
      change fullVertex p i (g*T^m*g⁻¹) ∈ H
      rw [map_mul,map_mul,map_inv]
      apply (le_sup_left : elem p m ≤ H)
      exact (inferInstance : (elem p m).Normal).conj_mem _ (vertex_parabolic m p i) _
  rw [← arithmetic_range_eq_ker mp,arithmeticRealization_range]
  apply sup_le
  · rintro _ ⟨a,rfl⟩
    rw [← vertex_restrict]
    exact lift false a.property
  · rintro _ ⟨a,rfl⟩
    rw [← vertex_restrict]
    exact lift true a.property

/-- In the relative elementary quotient, every principal-level element has a
representative in each deeper principal level. -/
theorem exists_deep_representative {m n p : ℕ} [Fact p.Prime] (hm : p.Coprime m)
    (hn : p.Coprime n) (npos : 0 < n) (g : SL(2,localized p)) (hg : arithmeticReduction hm g = 1) :
    ∃ h : SL(2,localized p), arithmeticReduction hn h = 1 ∧ symbol p m h = symbol p m g := by
  obtain ⟨e,he,h,hh,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (principal_le_elementary_sup hm hn npos hg)
  have vanish : symbol p m e = 1 := (QuotientGroup.eq_one_iff _).mpr he
  exact ⟨h,hh,by rw [map_mul,vanish,one_mul]⟩

end OggCES.CDT.Mennicke
