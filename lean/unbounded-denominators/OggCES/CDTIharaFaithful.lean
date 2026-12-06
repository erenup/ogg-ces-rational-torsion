module

public import OggCES.CDTIharaGeneration

/-! Faithfulness of the realization of the edge amalgam in SL₂(ℤ[1/p]).
A reduced word with k letters from the conjugated vertex has exact p-denominator p^k. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Ihara
open Matrix CongruenceSubgroup Monoid Monoid.CoprodI Monoid.PushoutI OggCES.J0
open scoped MatrixGroups

abbrev Letter (N : ℕ) := Σ _ : Bool, Gamma N
private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev VertexWord (N : ℕ) := Word (fun _ : Bool ↦ Gamma N)

private def singleNum (p : ℕ) {N : ℕ} (s : Letter N) : Mat ℤ :=
  if s.1 then !![p*s.2.val 0 0, s.2.val 0 1; (p:ℤ)^2*s.2.val 1 0, p*s.2.val 1 1] else s.2.val.val

private def num (p : ℕ) {N : ℕ} (s : List (Letter N)) : Mat ℤ := (s.map (singleNum p)).prod
def cost {N : ℕ} (s : List (Letter N)) : ℕ := s.countP (fun a ↦ a.1)
def evalWord {N p : ℕ} (s : List (Letter N)) : SL(2,localized p) :=
  (s.map (fun a ↦ arithmeticVertex N p a.1 a.2)).prod

private theorem product_eq_eval {N p : ℕ} (hp : p ≠ 0) (w : VertexWord N) :
    arithmeticRealization N p hp (PushoutI.ofCoprodI w.prod) = evalWord w.toList := by
  induction w using Word.consRecOn with
  | empty => simp [evalWord]
  | cons i g w hIdx h1 ih =>
    have eqn := DFunLike.congr_fun (arithmeticRealization_vertex N p hp i) g
    simp only [MonoidHom.comp_apply] at eqn
    rw [Word.prod_cons,map_mul,PushoutI.ofCoprodI_of,map_mul,eqn,ih]
    simp [evalWord,Word.cons]

private theorem singleNum_cast (p : ℕ) {N : ℕ} (s : Letter N) :
    (Int.castRingHom (localized p)).mapMatrix (singleNum p s) =
      ((p : localized p)^(if s.1 then 1 else 0)) • (arithmeticVertex N p s.1 s.2).val := by
  obtain ⟨_|_,g⟩ := s
  · simp only [Bool.false_eq_true, ↓reduceIte,pow_zero,one_smul]; rfl
  · simp only [↓reduceIte,pow_one]
    let u := localPrime p
    have h : (p:localized p) = (u:localized p) := by simp [u,localPrime]
    ext i k
    change ((!![(p:ℤ)*g.val 0 0,g.val 0 1;(p:ℤ)^2*g.val 1 0,(p:ℤ)*g.val 1 1] i k:ℤ):localized p) =
      (p:localized p) * !![(g.val 0 0:localized p), ↑u⁻¹*(g.val 0 1:localized p);
        (u:localized p)*(g.val 1 0:localized p), (g.val 1 1:localized p)] i k
    fin_cases i <;> fin_cases k <;> simp [h,pow_two,← mul_assoc]

private theorem scaledMatrices {R : Type*} [CommRing R] (a b : R) (X Y : Mat R) :
    (a • X) * (b • Y) = (a*b) • (X*Y) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem num_cast (p : ℕ) {N : ℕ} (s : List (Letter N)) :
    (Int.castRingHom (localized p)).mapMatrix (num p s) =
      ((p:localized p)^cost s) • (evalWord (p := p) s).val := by
  induction s with
  | nil => simp [num,evalWord,cost]
  | cons a s ih =>
    change (Int.castRingHom (localized p)).mapMatrix (singleNum p a * num p s) = _
    rw [map_mul,singleNum_cast,ih]
    apply (scaledMatrices _ _ _ _).trans
    congr 1
    · simp only [cost,List.countP_cons,← pow_add]
      split <;> congr 1 <;> omega

private def residue {N : ℕ} (p : ℕ) (l : List (Letter N)) : Mat (ZMod p) :=
  (Int.castRingHom (ZMod p)).mapMatrix (num p l)

private theorem residue_cons (p : ℕ) {N : ℕ} (a : Letter N) (l : List (Letter N)) :
    residue p (a::l) = (Int.castRingHom (ZMod p)).mapMatrix (singleNum p a) * residue p l := by
  exact map_mul (Int.castRingHom (ZMod p)).mapMatrix _ _

private theorem residue_true (p : ℕ) {N : ℕ} (g : Gamma N) :
    (Int.castRingHom (ZMod p)).mapMatrix (singleNum p ⟨true,g⟩) = !![0,(g.val 0 1:ZMod p);0,0] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [singleNum]

private theorem empty_of_none {N : ℕ} {w : VertexWord N} (h : w.fstIdx = none) : w = .empty := by
  apply Word.ext
  cases e : w.toList with
  | nil => rfl
  | cons a l => simp [Word.fstIdx,e] at h

private def shape {N : ℕ} (p : ℕ) (w : VertexWord N) : Prop :=
  if w.fstIdx = some true then ∀ k, residue p w.toList 1 k = 0
    else ∃ k, residue p w.toList 1 k ≠ 0

private theorem shape_nonzero {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N) (w : VertexWord N)
    (hr : PushoutI.Reduced (vertexMap (p := p)) w) :
    shape p w ∧ residue p w.toList ≠ 0 := by
  have prime : p.Prime := Fact.out
  have cop := prime.coprime_iff_not_dvd.mpr hp
  induction w using Word.consRecOn with
  | empty => exact ⟨by exact ⟨1,by simp [residue,num]⟩, by simp [residue,num]⟩
  | cons i g w hIdx h1 ih =>
    obtain ⟨sh,nz⟩ := ih (fun a ha ↦ hr a (List.mem_cons_of_mem _ ha))
    have hnon : g ∉ (vertexMap (p := p) i).range := hr ⟨i,g⟩ List.mem_cons_self
    have sh0 : w.fstIdx ≠ some true → ∃ k, residue p w.toList 1 k ≠ 0 := fun h ↦ by simpa [shape,h] using sh
    have sh1 (h : w.fstIdx = some true) : ∀ k, residue p w.toList 1 k = 0 := by simpa [shape,h] using sh
    cases i with
    | true =>
      have hb : (g.val 0 1:ZMod p) ≠ 0 := fun h ↦ hnon ((edge_second prime.pos cop g).mpr h)
      obtain ⟨k,hk⟩ := sh0 hIdx
      have eqn := residue_cons p ⟨true,g⟩ w.toList
      rw [residue_true] at eqn
      constructor
      · unfold shape
        simp only [Word.fstIdx_cons, ↓reduceIte]
        change ∀ j, residue p (⟨true,g⟩::w.toList) 1 j = 0
        simp [eqn,Matrix.mul_apply,Fin.sum_univ_two]
      · intro z
        change residue p (⟨true,g⟩::w.toList) = 0 at z
        have e := congrFun (congrFun (eqn.symm.trans z) 0) k
        simp [Matrix.mul_apply,Fin.sum_univ_two,hb,hk] at e
    | false =>
      have hc : (g.val 1 0:ZMod p) ≠ 0 := fun h ↦ hnon ((edge_first prime.pos cop g).mpr (Gamma0_mem.mpr h))
      have existRow : ∃ k, residue p (⟨false,g⟩::w.toList) 1 k ≠ 0 := by
        rw [residue_cons]
        change ∃ k, ((reduction p g.val).val * residue p w.toList) 1 k ≠ 0
        cases h : w.fstIdx with
        | none =>
          rw [empty_of_none h]
          exact ⟨0, by simpa [residue,num] using hc⟩
        | some t =>
          have ht : t = true := by cases t <;> simp_all
          subst t
          have top : ∃ k, residue p w.toList 0 k ≠ 0 := by
            by_contra! all
            exact nz (by ext i j; fin_cases i; exact all j; exact sh1 h j)
          obtain ⟨k,hk⟩ := top
          exact ⟨k,by simpa [Matrix.mul_apply,Fin.sum_univ_two,sh1 h,hc] using hk⟩
      constructor
      · unfold shape
        rw [Word.fstIdx_cons]
        exact existRow
      · obtain ⟨k,hk⟩ := existRow
        exact fun z ↦ hk (congrFun (congrFun z 1) k)

private theorem local_int_inj {p : ℕ} (hp : p ≠ 0) : Function.Injective (Int.castRingHom (localized p)) := by
  have h := IsLocalization.injective (localized p)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show (p:ℤ) ≠ 0 by exact_mod_cast hp))
  rw [RingHom.ext_int (algebraMap ℤ (localized p)) (Int.castRingHom _)] at h
  exact h

private theorem vertex_inj {N p : ℕ} (hp : p ≠ 0) (i : Bool) :
    Function.Injective (arithmeticVertex N p i) := by
  intro g h eqn
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro j k
  have e := congrArg (fun x : SL(2,localized p) ↦ x j k) eqn
  apply local_int_inj hp
  cases i with
  | false => exact e
  | true =>
    fin_cases j <;> fin_cases k
    · exact e
    · exact (localPrime p)⁻¹.isUnit.mul_right_injective e
    · exact (localPrime p).isUnit.mul_right_injective e
    · exact e

private theorem vertexMap_inj {N p : ℕ} (hp : p ≠ 0) (i : Bool) : Function.Injective (vertexMap (N := N) (p := p) i) := by
  intro x y e
  have hx := (arithmetic_intersection hp _ _).mpr x.property
  have hy := (arithmetic_intersection hp _ _).mpr y.property
  apply Subtype.ext
  cases i with
  | false =>
    change x.val.1 = y.val.1 at e
    exact Prod.ext e (vertex_inj hp true <| hx.symm.trans ((congrArg _ e).trans hy))
  | true =>
    change x.val.2 = y.val.2 at e
    exact Prod.ext (vertex_inj hp false <| hx.trans ((congrArg _ e).trans hy.symm)) e

private theorem normal_reduced {N p : ℕ} (d : NormalWord.Transversal (vertexMap (N := N) (p := p)))
    (w : NormalWord d) : PushoutI.Reduced (vertexMap (p := p)) w.toWord := by
  rintro ⟨i,g⟩ hg hmem
  have e1 := (d.compl i).equiv_snd_eq_self_of_mem_of_one_mem (vertexMap i).range.one_mem (w.normalized i g hg)
  have e2 := (d.compl i).equiv_snd_eq_one_of_mem_of_one_mem (d.one_mem i) hmem
  exact w.ne_one _ hg (congrArg Subtype.val (e1.symm.trans e2))

/-- An integral product of reduced letters has no letters from the second
vertex. Each such letter has a necessary factor p in the common denominator. -/
theorem reduced_integral_cost {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N) (w : VertexWord N)
    (hr : PushoutI.Reduced (vertexMap (p := p)) w) (a : SL(2,ℤ))
    (eqn : evalWord (p := p) w.toList = fullVertex p false a) : cost w.toList = 0 := by
  by_contra hcost
  have prime : p.Prime := Fact.out
  have z := num_cast p w.toList
  rw [eqn] at z
  have entries (i k : Fin 2) : num p w.toList i k = (p:ℤ)^cost w.toList * a i k := by
    apply local_int_inj prime.ne_zero
    have e := congrFun (congrFun z i) k
    change ((num p w.toList i k:ℤ):localized p) = (p:localized p)^cost w.toList * (a i k:localized p) at e
    simpa using e
  apply (shape_nonzero hp w hr).2
  ext i k
  change ((num p w.toList i k:ℤ):ZMod p) = 0
  rw [entries]
  simp [hcost]

private theorem of_false_of_zero {N p : ℕ} (w : VertexWord N) (hz : cost w.toList = 0) :
    PushoutI.ofCoprodI (φ := vertexMap (N := N) (p := p)) w.prod ∈ (PushoutI.of (φ := vertexMap (N := N) (p := p)) false).range := by
  induction w using Word.consRecOn with
  | empty => simp
  | cons i g w hIdx h1 ih =>
    change cost (⟨i,g⟩::w.toList) = 0 at hz
    cases i with
    | true => simp [cost] at hz
    | false =>
      have hc : cost w.toList = 0 := by simpa only [cost,List.countP_cons,Bool.false_eq_true,↓reduceIte,add_zero] using hz
      rw [Word.prod_cons,map_mul,PushoutI.ofCoprodI_of]
      exact (PushoutI.of (φ := vertexMap (N := N) (p := p)) false).range.mul_mem ⟨g,rfl⟩ (ih hc)

/-- The embedding of the edge amalgam in SL₂(ℤ[1/p]) is faithful. -/
theorem arithmeticRealization_injective {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N) :
    Function.Injective (arithmeticRealization N p (Fact.out : p.Prime).ne_zero) := by
  let pos := (Fact.out : p.Prime).ne_zero
  let φ := arithmeticRealization N p pos
  obtain ⟨d⟩ := NormalWord.transversal_nonempty (vertexMap (N := N) (p := p)) (vertexMap_inj pos)
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  let w := NormalWord.equiv (d := d) x
  have prod : w.prod = x := NormalWord.equiv.symm_apply_apply x
  let h := vertexMap false w.head
  have first (a : Gamma N) : φ (PushoutI.of false a) = arithmeticVertex N p false a :=
    DFunLike.congr_fun (arithmeticRealization_vertex N p pos false) a
  have base : PushoutI.base _ w.head = PushoutI.of (φ := vertexMap (p := p)) false h :=
    (PushoutI.of_apply_eq_base _ false _).symm
  have fact : PushoutI.of false h * PushoutI.ofCoprodI w.toWord.prod = x := by
    simpa only [NormalWord.prod,base] using prod
  have e : arithmeticVertex N p false h * evalWord (p := p) w.toList = 1 := by
    have e := (congrArg φ fact).trans hx
    rw [map_mul,first,show φ (PushoutI.ofCoprodI w.toWord.prod) = _ from product_eq_eval pos w.toWord] at e
    exact e
  have leg : evalWord (p := p) w.toList = fullVertex p false (h.val)⁻¹ := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_right e
  have hz := reduced_integral_cost hp w.toWord (normal_reduced d w) _ leg
  obtain ⟨b,hb⟩ := of_false_of_zero (p := p) w.toWord hz
  rw [← hb,← map_mul] at fact
  have eq1 : arithmeticVertex N p false (h*b) = 1 := by rw [← first,fact]; exact hx
  have one : h*b = 1 := vertex_inj pos false (eq1.trans (map_one _).symm)
  rw [← fact,one,map_one]

/-- The S-arithmetic amalgam decomposition at principal level prime to p. -/
def arithmeticAmalgamEquiv {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N) :
    amalgam N p ≃* (arithmeticReduction ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)).ker :=
  let φ := arithmeticRealization N p (Fact.out : p.Prime).ne_zero
  let k := (arithmeticReduction ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)).ker
  have range : φ.range = k := arithmetic_range_eq_ker hp
  let f := φ.codRestrict k fun x ↦ by rw [← range]; exact ⟨x,rfl⟩
  MulEquiv.ofBijective f ⟨fun _ _ h ↦ arithmeticRealization_injective hp (congrArg Subtype.val h),
    fun y ↦ by
      have hy := y.property
      change y.val ∈ k at hy
      have mem : y.val ∈ φ.range := by rw [range]; exact hy
      obtain ⟨x,hx⟩ := mem
      exact ⟨x,Subtype.ext hx⟩⟩

/-- The failure of the joint degeneracy map yields a nontrivial quotient of
the genuine S-arithmetic congruence group. Both restrictions to Γ(N) factor
through the original monodromy. This is the quotient to which CDT applies CSP. -/
theorem arithmetic_obstruction {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma N) (hn : cuspWidth H ∣ N)
    {Q : Type*} [Group Q] (f : Gamma N →* Q) (hf : Function.Surjective f)
    (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (failure : ¬ Function.Surjective ((f.comp (vertexMap (p := p) false)).prod
      (f.comp (vertexMap (p := p) true)))) :
    ∃ (D : Subgroup Q) (_ : D.Normal), Nontrivial (Q ⧸ D) ∧
      ∃ (π : Bool → Q →* Q ⧸ D)
        (φ : (arithmeticReduction ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)).ker →* Q ⧸ D),
        Function.Surjective φ ∧ ∀ i, Function.Surjective (π i) ∧
          (φ.comp (arithmeticAmalgamEquiv hp).toMonoidHom).comp (PushoutI.of i) = (π i).comp f := by
  obtain ⟨D,normal,ntr,π,F,hs,legs⟩ := amalgam_obstruction hp hH hn f hf hk failure
  let e := arithmeticAmalgamEquiv hp
  exact ⟨D,normal,ntr,π,F.comp e.symm.toMonoidHom,hs.comp e.symm.surjective, fun i ↦
    ⟨(legs i).1, by ext g; simpa [e] using DFunLike.congr_fun (legs i).2 g⟩⟩

end OggCES.CDT.Ihara
