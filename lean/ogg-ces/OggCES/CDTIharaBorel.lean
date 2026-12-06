import OggCES.CDTIharaPerfect
import OggCES.CDTNewElementOfIhara

/-! Independent correction of the unipotent part of the congruence
coordinate in the prime-dilation diagram. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open Matrix ModularGroup CongruenceSubgroup OggCES.CDT.Ihara OggCES.J0 OggCES.J0.CongruenceFourier
open scoped MatrixGroups

private theorem edge_lower_zero {n p : ℕ} (e : edge n p) : edgeReduction n p e 1 0 = 0 := by
  change ((e.val.1.val 1 0:ℤ):ZMod p) = 0
  rw [e.property.2.2.1]
  simp

/-- The diagonal character of the first, upper triangular edge coordinate. -/
def edgeDiagonal (n p : ℕ) : edge n p →* (ZMod p)ˣ where
  toFun e := Units.mkOfMulEqOne (edgeReduction n p e 0 0) (edgeReduction n p e 1 1) (by
    have h := (edgeReduction n p e).property
    simpa only [det_fin_two,edge_lower_zero,mul_zero,sub_zero] using h)
  map_one' := by ext; change (edgeReduction n p 1) 0 0 = 1; rw [map_one]; rfl
  map_mul' x y := by
    apply Units.ext
    change (edgeReduction n p (x*y)) 0 0 = (edgeReduction n p x) 0 0*(edgeReduction n p y) 0 0
    rw [map_mul]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,edge_lower_zero,mul_zero,add_zero]

private theorem trans_period {n : ℕ} {H : Subgroup SL(2,ℤ)} (hw : cuspWidth H ∣ n) (k : ℕ) :
    T^(n*k) ∈ H := by simpa using (width_dvd_iff H (n*k)).mp (hw.trans (dvd_mul_right _ _)) 1

/-- Any edge reduction with diagonal 1 can be realized with both monodromy
coordinates simultaneously equal to 1. -/
theorem lift_unipotent_edge {n p : ℕ} [Fact p.Prime] (hp : ¬p∣n)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma n) (hw : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] (f : Gamma n →* Q) (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (e : edge n p) (diag : edgeDiagonal n p e=1) :
    ∃ u : edge n p, f (vertexMap false u)=1 ∧ f (vertexMap true u)=1 ∧
      edgeReduction n p u = edgeReduction n p e := by
  let b := edgeReduction n p e 0 1
  let k := (b/(n:ZMod p)).val
  have nonz : (n:ZMod p) ≠ 0 := fun z ↦ hp ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have bk : ((n*k:ℕ):ZMod p)=b := by
    dsimp only [k]
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    field_simp
  let x := T^(n*k)
  let y := T^(n*(p*k))
  have hx : x∈H := trans_period hw k
  have hy : y∈H := trans_period hw (p*k)
  have rel : DilationRel p x y := by
    dsimp only [DilationRel,x,y]
    rw [← zpow_natCast,← zpow_natCast,coe_T_zpow,coe_T_zpow]
    simp
    ring
  let u : edge n p := ⟨(⟨x,hH hx⟩,⟨y,hH hy⟩),rel⟩
  have aa : edgeReduction n p e 0 0 = 1 := congrArg Units.val diag
  have dd : edgeReduction n p e 1 1 = 1 := by
    have det := (edgeReduction n p e).property
    simpa only [det_fin_two,aa,one_mul,edge_lower_zero,mul_zero,sub_zero] using det
  refine ⟨u,hk ⟨x,hx⟩,hk ⟨y,hy⟩,?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change (((T^(n*k)) i j:ℤ):ZMod p) = _
  rw [← zpow_natCast,coe_T_zpow]
  fin_cases i <;> fin_cases j
  · simpa using aa.symm
  · simpa using bk
  · simpa using (edge_lower_zero e).symm
  · simpa using dd.symm

private abbrev pairMap {n p : ℕ} {Q : Type*} [Group Q] (f : Gamma n →* Q) :=
  (f.comp (vertexMap (p:=p) false)).prod (f.comp (vertexMap (p:=p) true))

private theorem triple_of_diagonal {n p : ℕ} [Fact p.Prime] (hp : ¬p∣n)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma n) (hw : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] (f : Gamma n →* Q) (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (both : Function.Surjective (pairMap (p:=p) f))
    (liftD : ∀ e : edge n p, ∃ w : edge n p, pairMap f w=1 ∧ edgeDiagonal n p w=edgeDiagonal n p e) :
    Function.Surjective (jointEdgeMap (p:=p) f) := by
  rintro ⟨a,b,⟨_,⟨v,rfl⟩⟩⟩
  obtain ⟨g,hg⟩ := both (a,b)
  let y := g⁻¹*v
  obtain ⟨w,hw1,hwd⟩ := liftD y
  have dx : edgeDiagonal n p (w⁻¹*y)=1 := by rw [map_mul,map_inv,hwd,inv_mul_cancel]
  obtain ⟨u,hu0,hu1,hur⟩ := lift_unipotent_edge hp hH hw f hk (w⁻¹*y) dx
  have hu : pairMap f u = 1 := Prod.ext hu0 hu1
  refine ⟨g*w*u,?_⟩
  have pair : pairMap f (g*w*u) = (a,b) := by rw [map_mul,map_mul,hg,hw1,hu,mul_one,mul_one]
  have red : edgeReduction n p (g*w*u) = edgeReduction n p v := by
    rw [map_mul,map_mul,hur,map_mul,map_inv,show y=g⁻¹*v from rfl,map_mul,map_inv]
    group
  have h0 := congrArg Prod.fst pair
  have h1 := congrArg Prod.snd pair
  exact Prod.ext h0 (Prod.ext h1 (Subtype.ext red))

private theorem map_derived_surjective {A B : Type*} [Group A] [Group B]
    {f : A →* B} (hf : Function.Surjective f) : (commutator A).map f = commutator B := by
  simp only [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf]

/-- Powers by the abelianization order can be realized independently in the
diagonal coordinate. -/
private theorem lift_diagonal_power {n p : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (f : Gamma n →* Q) (both : Function.Surjective (pairMap (p := p) f)) (e : edge n p) :
    ∃ t : edge n p, pairMap f t = 1 ∧
      edgeDiagonal n p t = edgeDiagonal n p e ^ Nat.card (Abelianization Q) := by
  let k := Nat.card (Abelianization Q)
  have power_mem (x : Q) : x^k ∈ commutator Q := by
    apply (QuotientGroup.eq_one_iff _).mp
    change Abelianization.of (x^k) = 1
    rw [map_pow]
    exact pow_card_eq_one'
  have derived : commutator (Q×Q) = (commutator Q).prod (commutator Q) := by
    have top : (⊤ : Subgroup (Q×Q)) = (⊤ : Subgroup Q).prod ⊤ := by ext; simp
    rw [commutator_def,top,Subgroup.commutator_prod_prod]
    rfl
  have m : pairMap f (e^k) ∈ (commutator (edge n p)).map (pairMap f) := by
    rw [map_derived_surjective both,derived,map_pow]
    exact ⟨power_mem _,power_mem _⟩
  obtain ⟨v,hv,he⟩ := m
  let t := v⁻¹*e^k
  have ht : pairMap f t = 1 := by
    dsimp only [t]
    rw [map_mul,map_inv,he,inv_mul_cancel]
  have trivial : edgeDiagonal n p v=1 := Abelianization.commutator_subset_ker (edgeDiagonal n p) hv
  have dt : edgeDiagonal n p t = edgeDiagonal n p e ^ k := by
    dsimp only [t]
    rw [map_mul,map_inv,trivial,inv_one,one_mul,map_pow]
  exact ⟨t, ht, dt⟩

/-- The diagonal of the edge reduction only depends on abelian quotients.
Independence of both degeneracies extends to the full reduction when the
abelianization order is coprime to p−1. -/
theorem jointEdgeMap_surjective_of_abelian_coprime {n p : ℕ} [Fact p.Prime] (hp : ¬p∣n)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma n) (hw : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q) (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (both : Function.Surjective ((f.comp (vertexMap (p:=p) false)).prod (f.comp (vertexMap (p:=p) true))))
    (cop : (Nat.card (Abelianization Q)).Coprime (p-1)) : Function.Surjective (jointEdgeMap (p:=p) f) := by
  apply triple_of_diagonal hp hH hw f hk both
  intro e
  let k := Nat.card (Abelianization Q)
  obtain ⟨t, ht, dt⟩ := lift_diagonal_power f both e
  obtain ⟨a,b,bez⟩ := Nat.isCoprime_iff_coprime.mpr cop
  refine ⟨t^a,by rw [map_zpow,ht,_root_.one_zpow],?_⟩
  have period : edgeDiagonal n p e ^ (p-1) = 1 := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card_units] using
      (pow_card_eq_one' : (edgeDiagonal n p e) ^ Nat.card (ZMod p)ˣ = 1)
  rw [map_zpow,dt,← zpow_natCast,← _root_.zpow_mul]
  have eqn : (k:ℤ)*a + ((p-1:ℕ):ℤ)*b = 1 := by rw [mul_comm _ a,mul_comm _ b]; exact bez
  have extra : edgeDiagonal n p e ^ (((p-1:ℕ):ℤ)*b) = 1 := by
    rw [_root_.zpow_mul,zpow_natCast,period,_root_.one_zpow]
  calc
    _ = edgeDiagonal n p e ^ ((k:ℤ)*a) * edgeDiagonal n p e ^ (((p-1:ℕ):ℤ)*b) := by rw [extra,mul_one]
    _ = edgeDiagonal n p e := by rw [← _root_.zpow_add,eqn,_root_.zpow_one]

/-- When the abelianization order is coprime to half of `p - 1`, it suffices
to lift the diagonal sign with both degeneracy coordinates trivial. -/
theorem jointEdgeMap_surjective_of_diagonal_neg_one {n p : ℕ} [Fact p.Prime] (odd : Odd p)
    (hp : ¬ p ∣ n) {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n) (hw : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q)
    (hk : ∀ h : H, f ⟨h.val, hH h.property⟩ = 1)
    (both : Function.Surjective ((f.comp (vertexMap (p := p) false)).prod
      (f.comp (vertexMap (p := p) true))))
    (cop : (Nat.card (Abelianization Q)).Coprime ((p - 1) / 2))
    (sign : ∃ v : edge n p, f (vertexMap false v) = 1 ∧ f (vertexMap true v) = 1 ∧
      edgeDiagonal n p v = -1) : Function.Surjective (jointEdgeMap (p := p) f) := by
  apply triple_of_diagonal hp hH hw f hk both
  intro e
  let k := Nat.card (Abelianization Q)
  let d := (p - 1) / 2
  obtain ⟨t, ht, dt⟩ := lift_diagonal_power f both e
  have period : edgeDiagonal n p e ^ (p - 1) = 1 := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using
      (pow_card_eq_one' : (edgeDiagonal n p e) ^ Nat.card (ZMod p)ˣ = 1)
  have sq : ((edgeDiagonal n p e ^ d : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    have ed : d * 2 = p - 1 := by obtain ⟨j, hj⟩ := odd; dsimp [d]; omega
    norm_cast
    rw [← pow_mul, ed, period]
    rfl
  have lift : ∃ u : edge n p, pairMap f u = 1 ∧ edgeDiagonal n p u = edgeDiagonal n p e ^ d := by
    rcases sq_eq_one_iff.mp sq with pos | neg
    · exact ⟨1, map_one _, (map_one _).trans (Units.ext pos).symm⟩
    · obtain ⟨v, hv, hw', dv⟩ := sign
      exact ⟨v, Prod.ext hv hw', dv.trans (Units.ext neg).symm⟩
  obtain ⟨u, hu, du⟩ := lift
  obtain ⟨a, b, bez⟩ := Nat.isCoprime_iff_coprime.mpr cop
  have sum : (k : ℤ) * a + (d : ℤ) * b = 1 := by
    rw [mul_comm _ a, mul_comm _ b]
    exact bez
  refine ⟨t ^ a * u ^ b, by simp only [map_mul, map_zpow, ht, hu, _root_.one_zpow, one_mul], ?_⟩
  rw [map_mul, map_zpow, map_zpow, dt, du,
    ← zpow_natCast (edgeDiagonal n p e) (Nat.card (Abelianization Q)),
    ← zpow_natCast (edgeDiagonal n p e) d, ← _root_.zpow_mul, ← _root_.zpow_mul,
    ← _root_.zpow_add, sum, _root_.zpow_one]

/-- The coprime-order version follows by taking the abelianization quotient. -/
theorem jointEdgeMap_surjective_of_coprime {n p : ℕ} [Fact p.Prime] (hp : ¬p∣n)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma n) (hw : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q) (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (both : Function.Surjective ((f.comp (vertexMap (p:=p) false)).prod (f.comp (vertexMap (p:=p) true))))
    (cop : (Nat.card Q).Coprime (p-1)) : Function.Surjective (jointEdgeMap (p:=p) f) := by
  apply jointEdgeMap_surjective_of_abelian_coprime hp hH hw f hk both
  exact cop.coprime_dvd_left (Subgroup.card_dvd_of_surjective (QuotientGroup.mk' (commutator Q)) (QuotientGroup.mk'_surjective (commutator Q)))

/-- Perfect finite monodromy has the full three-coordinate independence,
including the prescribed reduction modulo the dilating prime. -/
theorem jointEdgeMap_surjective_of_perfect {n p : ℕ} [Fact p.Prime] (hp : ¬p∣n)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma n) (hw : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] [Group.IsPerfect Q] (f : Gamma n →* Q) (hf : Function.Surjective f)
    (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1) : Function.Surjective (jointEdgeMap (p:=p) f) := by
  have both := joint_surjective_of_perfect hp hH hw f hf hk
  apply triple_of_diagonal hp hH hw f hk both
  intro e
  have perf : commutator (Q×Q) = ⊤ := by
    calc
      _ = (commutator Q).prod (commutator Q) := by
        have top : (⊤ : Subgroup (Q×Q)) = (⊤ : Subgroup Q).prod ⊤ := by ext; simp
        rw [commutator_def,top,Subgroup.commutator_prod_prod]
        rfl
      _ = _ := by simp
  have all : (commutator (edge n p)).map (pairMap (p:=p) f) = ⊤ := (map_derived_surjective both).trans perf
  obtain ⟨v,hv,he⟩ := all.ge (Subgroup.mem_top (pairMap f e))
  have trivial : edgeDiagonal n p v=1 := Abelianization.commutator_subset_ker (edgeDiagonal n p) hv
  exact ⟨v⁻¹*e,by rw [map_mul,map_inv,he,inv_mul_cancel],by rw [map_mul,map_inv,trivial,inv_one,one_mul]⟩

end OggCES.CDT.WeakFields
