module

public import OggCES.CDTMennickeDiagonal
public import OggCES.CDTMennickeLayers
public import OggCES.CDTMennickeScaling
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! Centrality of the actual principal subgroup modulo relative elementary
matrices in SL₂(ℤ[1/p]). -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Mennicke
open Matrix ModularGroup OggCES.CDT.Ihara
open scoped MatrixGroups

private def centralizerAt {m p : ℕ} (hm : p.Coprime m) : Subgroup (quotient p m) :=
  Subgroup.centralizer ((arithmeticReduction hm).ker.map (symbol p m))

private instance {m p : ℕ} (hm : p.Coprime m) : (centralizerAt hm).Normal := by
  let _ := Subgroup.Normal.map (inferInstance : (arithmeticReduction hm).ker.Normal) (symbol p m)
    (QuotientGroup.mk'_surjective _)
  exact Subgroup.normal_centralizer

private theorem diagonal_mem {m p : ℕ} [Fact p.Prime] (hm : p.Coprime m) :
    symbol p m (torus (localPrime p)) ∈ centralizerAt hm := by
  rintro _ ⟨x,hx,rfl⟩
  exact (diagonal_centralizes ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hm) x hx).eq.symm

private theorem upper_commutator {R : Type*} [CommRing R] (u : Rˣ) (t : R) :
    unip (((u:R)^2-1)*t) = torus u * unip t * (torus u)⁻¹ * (unip t)⁻¹ := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.SL2_inv_expl]
  change !![1,((u:R)^2-1)*t;0,1] i j =
    (!![(u:R),0;0,(↑u⁻¹:R)] * !![1,t;0,1] * !![(↑u⁻¹:R),-0;-0,(u:R)] * !![1,-t;-0,1]) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]; ring

private theorem large_upper {p m : ℕ} [Fact p.Prime] (hm : p.Coprime m) (t : localized p) :
    symbol p m (unip (((p:localized p)^2-1)*t)) ∈ centralizerAt hm := by
  let D := torus (localPrime p)
  let U := unip t
  have hd := diagonal_mem hm
  have h : symbol p m D * (symbol p m U * (symbol p m D)⁻¹ * (symbol p m U)⁻¹) ∈ centralizerAt hm :=
    (centralizerAt hm).mul_mem hd ((inferInstance : (centralizerAt hm).Normal).conj_mem _
       ((centralizerAt hm).inv_mem hd) _)
  have hu : (localPrime p:localized p) = (p:localized p) := by simp [localPrime]
  rw [← hu,upper_commutator,map_mul,map_mul,map_mul,map_inv,map_inv]
  simpa only [mul_assoc] using h

private theorem unscale_principal {m r p : ℕ} (h₁ : p.Coprime (m*r)) (h₂ : p.Coprime (m*r*r))
    (g : SL(2,localized p)) (hg : arithmeticReduction h₂ g = 1) :
    ∃ x : SL(2,localized p), arithmeticReduction h₁ x = 1 ∧ Rescales (r:localized p) x g := by
  have d (i j : Fin 2) : (((m*r*r:ℕ):localized p)) ∣ g i j-(1:SL(2,localized p)) i j := by
    apply (reduce_eq_zero_iff_dvd h₂ _).mp
    rw [map_sub]
    apply sub_eq_zero.mpr
    have hr := congrArg (fun z : SL(2,ZMod (m*r*r)) ↦ z i j) hg
    have h1 := congrArg (fun z : SL(2,ZMod (m*r*r)) ↦ z i j) (map_one (arithmeticReduction h₂))
    exact hr.trans h1.symm
  have e00 := d 0 0
  have e01 := d 0 1
  have e10 := d 1 0
  have e11 := d 1 1
  simp only [Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply_eq,Matrix.one_apply_ne (show (0:Fin 2) ≠ 1 by decide),Matrix.one_apply_ne (show (1:Fin 2) ≠ 0 by decide),sub_zero,Nat.cast_mul] at e00 e01 e10 e11
  obtain ⟨a,ha⟩ := e00
  obtain ⟨b,hb⟩ := e01
  obtain ⟨c,hc⟩ := e10
  obtain ⟨d',hd⟩ := e11
  let q := (m:localized p)*r*c
  have qr : (r:localized p)*q = g 1 0 := by rw [hc]; dsimp only [q]; ring
  let x : SL(2,localized p) := ⟨!![g 0 0,(r:localized p)*g 0 1;q,g 1 1],by
    have det : g 0 0*g 1 1 - g 0 1*g 1 0=1 := by simpa only [det_fin_two] using g.property
    simp only [Matrix.det_fin_two_of]
    rw [← qr] at det
    linear_combination det⟩
  refine ⟨x, ?_,⟨rfl,rfl,qr,rfl⟩⟩
  have az : (reduceAway h₁) (g 0 0-1) = 0 := (reduce_eq_zero_iff_dvd h₁ _).mpr ⟨(r:localized p)*a,by rw [ha,Nat.cast_mul]; ring⟩
  have bz : (reduceAway h₁) ((r:localized p)*g 0 1) = 0 := (reduce_eq_zero_iff_dvd h₁ _).mpr ⟨(r:localized p)^2*b,by rw [hb,Nat.cast_mul]; ring⟩
  have cz : (reduceAway h₁) q = 0 := (reduce_eq_zero_iff_dvd h₁ _).mpr ⟨c,by simp [q]⟩
  have dz : (reduceAway h₁) (g 1 1-1) = 0 := (reduce_eq_zero_iff_dvd h₁ _).mpr ⟨(r:localized p)*d',by rw [hd,Nat.cast_mul]; ring⟩
  simp only [map_sub,map_one,sub_eq_zero] at az dz
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change reduceAway h₁ ((!![g 0 0,(r:localized p)*g 0 1;q,g 1 1]) i j) = _
  fin_cases i <;> fin_cases j <;> first | exact az | exact bz | exact cz | exact dz

/-- Every upper unipotent centralizes the principal subgroup modulo relative
elementary matrices, without any restriction at primes dividing p²−1. -/
theorem upper_centralizes {p m : ℕ} [Fact p.Prime] (hm : p.Coprime m) (t : localized p)
    (g : SL(2,localized p)) (hg : arithmeticReduction hm g = 1) :
    Commute (symbol p m (unip t)) (symbol p m g) := by
  have prime : p.Prime := Fact.out
  have sq : 1 ≤ p^2 := Nat.one_le_pow _ _ prime.pos
  let r := p^2-1
  have rp : 0 < r := by dsimp [r]; have := prime.two_le; nlinarith [Nat.sub_add_cancel sq]
  have mr : p.Coprime r := by
    apply prime.coprime_iff_not_dvd.mpr
    intro div
    have d : p ∣ p^2 := dvd_pow_self _ (by decide : 2 ≠ 0)
    have eqn : p^2 = r+1 := by dsimp only [r]; omega
    rw [eqn] at d
    exact prime.not_dvd_one ((Nat.dvd_add_right div).mp d)
  have pos : 0 < m := Nat.pos_of_ne_zero (fun e ↦ prime.coprime_iff_not_dvd.mp hm (e ▸ dvd_zero _))
  have h₁ := hm.mul_right mr
  have h₂ := h₁.mul_right mr
  obtain ⟨h,hh,eqn⟩ := exists_deep_representative hm h₂ (by positivity) g hg
  obtain ⟨y,hy,yr⟩ := unscale_principal h₁ h₂ h hh
  have rc : (r:localized p) = (p:localized p)^2-1 := by
    dsimp [r]; rw [Nat.cast_sub sq,Nat.cast_pow,Nat.cast_one]
  let U := unip ((r:localized p)*t)
  have ur : Rescales (r:localized p) U (unip t) := ⟨rfl,rfl,by simp [U,unip],rfl⟩
  have uc : symbol p (m*r) U ∈ centralizerAt h₁ := by simpa only [U,rc] using large_upper h₁ t
  have comm : symbol p (m*r) y * symbol p (m*r) U = symbol p (m*r) U * symbol p (m*r) y := uc _ ⟨y,hy,rfl⟩
  have killed : U*y*U⁻¹*y⁻¹ ∈ elem p (m*r) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change symbol p (m*r) (U*y*U⁻¹*y⁻¹) = 1
    simp only [map_mul,map_inv,← comm,mul_inv_cancel_right,mul_inv_cancel]
  obtain ⟨v,hv,rv⟩ := scale_elementary p m r _ killed
  let _ : IsDomain (localized p) := Localization.Away.isDomain (by exact_mod_cast prime.ne_zero : (p:ℤ)≠0)
  have rn : (r:localized p) ≠ 0 := by
    have inj := IsLocalization.injective (localized p) (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show (p:ℤ) ≠ 0 by exact_mod_cast prime.ne_zero))
    have neq : (r:ℤ) ≠ 0 := by exact_mod_cast rp.ne'
    simpa only [map_natCast,map_zero] using fun e ↦ neq (inj (show (algebraMap ℤ (localized p)) (r:ℤ) = (algebraMap ℤ (localized p)) 0 from e))
  have ev := rv.unique rn (((ur.mul yr).mul ur.inv).mul yr.inv)
  rw [ev] at hv
  have van : symbol p m (unip t*h*(unip t)⁻¹*h⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hv
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,mul_inv_eq_iff_eq_mul,eqn] at van
  exact van

private theorem lower_central {p m : ℕ} [Fact p.Prime] (hm : p.Coprime m) (t : localized p) :
    symbol p m (low t) ∈ centralizerAt hm := by
  have hu : symbol p m (unip (-t)) ∈ centralizerAt hm := by
    rintro _ ⟨x,hx,rfl⟩
    exact (upper_centralizes hm _ x hx).eq.symm
  let W : SL(2,localized p) := ⟨!![0,(-1:localized p);1,0],by simp⟩
  have rel : W*unip (-t)*W⁻¹ = low t := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    change (!![0,(-1:localized p);1,0] * !![1,-t;0,1] * !![0,-(-1:localized p);-(1:localized p),0]) i j = _
    fin_cases i <;> fin_cases j <;> simp [low,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [← rel,map_mul,map_mul,map_inv]
  exact (inferInstance : (centralizerAt hm).Normal).conj_mem _ hu _

/-- Every principal-level matrix maps to the center of the full S-arithmetic
group modulo elementary matrices of that level. -/
theorem principal_image_central {p m : ℕ} [Fact p.Prime] (hm : p.Coprime m) :
    (arithmeticReduction hm).ker.map (symbol p m) ≤ Subgroup.center (quotient p m) := by
  let H := (centralizerAt hm).comap (symbol p m)
  have upper (x : localized p) : unip x ∈ H := by
    rintro _ ⟨g,hg,rfl⟩
    exact (upper_centralizes hm _ g hg).eq.symm
  have lower (x : localized p) : low x ∈ H := lower_central hm x
  have vertices (i : Bool) : (fullVertex p i).range ≤ H := by
    have all : ⊤ ≤ H.comap (fullVertex p i) := by
      rw [← _root_.SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
      rintro g (rfl|h)
      · let u : (localized p)ˣ := if i then (localPrime p)⁻¹ else 1
        have rel : fullVertex p i S = unip (-(u:localized p))*low (↑u⁻¹:localized p)*unip (-(u:localized p)) := by
          apply Matrix.SpecialLinearGroup.ext
          intro j k
          have calcS : (unip (-(u:localized p))*low (↑u⁻¹:localized p)*unip (-(u:localized p))).val = !![0,-(u:localized p);(↑u⁻¹:localized p),0] := by
            ext a b
            change (!![1,-(u:localized p);0,1] * !![1,0;(↑u⁻¹:localized p),1] * !![1,-(u:localized p);0,1]) a b = _
            fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
            · linear_combination -u.mul_inv
            · left; linear_combination -u.mul_inv
            · linear_combination -u.inv_mul
          rw [calcS]
          cases i with
          | false =>
            change (S j k:localized p) = _
            rw [coe_S]
            fin_cases j <;> fin_cases k <;> simp [u]
          | true =>
            change !![(S 0 0:localized p), ↑(localPrime p)⁻¹*(S 0 1:localized p);
              (localPrime p:localized p)*(S 1 0:localized p),(S 1 1:localized p)] j k = _
            rw [coe_S]
            fin_cases j <;> fin_cases k <;> simp [u]; ring
        change fullVertex p i S ∈ H
        rw [rel]
        exact H.mul_mem (H.mul_mem (upper _) (lower _)) (upper _)
      · have e : g=T := h
        subst g
        have rel : ∃ t : localized p, fullVertex p i T = unip t := by
          refine ⟨if i then ↑(localPrime p)⁻¹ else 1,?_⟩
          apply Matrix.SpecialLinearGroup.ext
          intro j k
          cases i with
          | false =>
            change (T j k:localized p) = _
            rw [coe_T]
            fin_cases j <;> fin_cases k <;> simp [unip]
          | true =>
            change !![(T 0 0:localized p), ↑(localPrime p)⁻¹*(T 0 1:localized p);
              (localPrime p:localized p)*(T 1 0:localized p),(T 1 1:localized p)] j k = _
            rw [coe_T]
            fin_cases j <;> fin_cases k <;> simp [unip]
        obtain ⟨t,ht⟩ := rel
        change fullVertex p i T ∈ H
        rw [ht]
        exact upper t
    rintro _ ⟨g,rfl⟩
    exact all (by trivial : g∈(⊤:Subgroup SL(2,ℤ)))
  have full : ⊤ ≤ H := full_vertices_generate p ▸ sup_le (vertices false) (vertices true)
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (elem p m) y
  have mem : symbol p m z ∈ centralizerAt hm := full (by trivial : z ∈ (⊤:Subgroup SL(2,localized p)))
  exact (mem x hx).symm

end OggCES.CDT.Mennicke
