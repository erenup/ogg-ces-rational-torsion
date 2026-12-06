import OggCES.CDTWeakModularFields
import OggCES.TowerInteriorGerms
import OggCES.MeromorphicCuspEquations

/-! A field of genuine meromorphic representatives invariant under all conjugates
of T^n, equipped with compatible cusp realizations at divisible widths. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 CongruenceFourier UpperHalfPlane Function Filter ModularForm CongruenceSubgroup
  TraceCongruence LaurentEvaluation AnalyticPoles Matrix ModularGroup CDTLambdaCoordinate
open scoped MatrixGroups Topology

def WidthInvariant (n : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ (g : SL(2,ℤ)) (z : ℍ), f ((g*T^n*g⁻¹) • z) = f z

def RealizesWidth (n : ℕ) (x : PuiseuxAmbient) : Prop :=
  ∃ a : ℕ+, ∀ W : ℕ, ∀ hW : 0<W, (a:ℕ) ∣ W →
    ∃ (f : ℍ → ℂ) (Y : ℂ → ℂ) (u : LaurentSeries ℂ),
      (∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ)) ∧ WidthInvariant n f ∧
      MeromorphicAt Y 0 ∧ (∀ z : ℍ, f z = Y (Periodic.qParam W z)) ∧
      CuspEval u Y ∧ laurentAt hW u = x

theorem constant_realizes (n : ℕ) (c : ℂ) : RealizesWidth n (HahnSeries.C c) := by
  refine ⟨1,fun W hW _ ↦ ⟨fun _ ↦ c,fun _ ↦ c,HahnSeries.C c,fun _ ↦ MeromorphicAt.const _ _,
    fun _ _ ↦ rfl, MeromorphicAt.const _ _,fun _ ↦ rfl,Eventually.of_forall (fun q ↦ eval_C c q),laurentAt_C hW c⟩⟩

theorem binary_realizes {n : ℕ} {x y : PuiseuxAmbient} (hx : RealizesWidth n x) (hy : RealizesWidth n y)
    (op : ℂ → ℂ → ℂ) (lop : LaurentSeries ℂ → LaurentSeries ℂ → LaurentSeries ℂ)
    (hop : PuiseuxAmbient → PuiseuxAmbient → PuiseuxAmbient)
    (reg : ∀ {a b : ℂ → ℂ} {q : ℂ}, MeromorphicAt a q → MeromorphicAt b q →
      MeromorphicAt (fun t ↦ op (a t) (b t)) q)
    (evop : ∀ {A B : LaurentSeries ℂ} {q a b : ℂ}, q≠0 → Evaluates A q a → Evaluates B q b →
      Evaluates (lop A B) q (op a b))
    (embed : ∀ {W : ℕ} (hW : 0<W) (A B), laurentAt hW (lop A B) = hop (laurentAt hW A) (laurentAt hW B)) :
    RealizesWidth n (hop x y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,fun W hW dv ↦ ?_⟩
  obtain ⟨f,F,A,fm,fi,Fm,fv,ef,ea⟩ := ha W hW ((dvd_mul_right (a:ℕ) (b:ℕ)).trans dv)
  obtain ⟨g,G,B,gm,gi,Gm,gv,eg,eb⟩ := hb W hW ((dvd_mul_left (b:ℕ) (a:ℕ)).trans dv)
  exact ⟨fun z ↦ op (f z) (g z),fun q ↦ op (F q) (G q),lop A B,
    fun z ↦ reg (fm z) (gm z),fun k z ↦ congrArg₂ op (fi k z) (gi k z),
    reg Fm Gm,fun z ↦ congrArg₂ op (fv z) (gv z),by
      filter_upwards [ef,eg,self_mem_nhdsWithin] with q h k nq
      exact evop (show q≠0 from nq) h k,by rw [embed,ea,eb]⟩

def widthField (n : ℕ) : Subfield PuiseuxAmbient where
  carrier := {x | RealizesWidth n x}
  zero_mem' := by change RealizesWidth n 0; simpa only [map_zero] using constant_realizes n 0
  one_mem' := by change RealizesWidth n 1; simpa only [map_one] using constant_realizes n 1
  add_mem' a b := binary_realizes a b (·+·) (·+·) (·+·) (fun h k ↦ h.add k)
    (fun _ h k ↦ h.add k) (fun _ _ _ ↦ map_add ..)
  mul_mem' a b := binary_realizes a b (·*·) (·*·) (·*·) (fun h k ↦ h.mul k)
    (fun nq h k ↦ h.mul nq k) (fun _ _ _ ↦ map_mul ..)
  neg_mem' := by
    rintro x ⟨a,h⟩
    refine ⟨a,fun W hW dv ↦ ?_⟩
    obtain ⟨f,Y,A,fm,fi,ym,v,e,em⟩ := h W hW dv
    refine ⟨-f,-Y,-A,fun z ↦ (fm z).neg,fun g z ↦ congrArg Neg.neg (fi g z),ym.neg,
      fun z ↦ congrArg Neg.neg (v z),?_,by rw [map_neg,em]⟩
    filter_upwards [e] with q hq
    have zero : Evaluates 0 q 0 := by simpa using eval_C 0 q
    simpa using zero.sub hq
  inv_mem' := by
    rintro x ⟨a,h⟩
    refine ⟨a,fun W hW dv ↦ ?_⟩
    obtain ⟨f,Y,A,fm,fi,ym,v,e,em⟩ := h W hW dv
    exact ⟨f⁻¹,Y⁻¹,A⁻¹,fun z ↦ (fm z).inv,fun g z ↦ congrArg Inv.inv (fi g z),ym.inv,
      fun z ↦ congrArg Inv.inv (v z),eval_inv ym e,by rw [map_inv₀,em]⟩

theorem generator_mem_width {n : ℕ} (i : TowerGenerator) (h : WidthInvariant n i.f) :
    i.value.val ∈ widthField n := by
  refine ⟨i.width,fun W hW dv ↦ ?_⟩
  obtain ⟨a,rep,ea⟩ := i.at_divisible_width hW dv
  obtain ⟨Y,ym,val,ev⟩ := rep.evaluates
  exact ⟨i.f,Y,classicalLaurent a,i.modular.2.1,h,ym,val,ev,(laurentAt_classical hW a).trans ea⟩

/-- If a genuine congruence-tower element has weak-field representatives of
width dividing n, its stabilizer contains Γ(n). -/
theorem principal_of_widthField {n : ℕ} {x : tower} (mem : x.val ∈ widthField n) :
    x ∈ slashFixed (Gamma n) := by
  obtain ⟨a,h⟩ := mem
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective x
  let W : ℕ := a*i.width
  have hp : 0<W := Nat.mul_pos a.property i.width.property
  obtain ⟨f,F,A,fm,fi,Fm,v,e,em⟩ := h W hp (dvd_mul_right _ _)
  obtain ⟨b,rep,eb⟩ := i.at_divisible_width hp (dvd_mul_left _ _)
  obtain ⟨Y,ym,val,ev⟩ := rep.evaluates
  have same : A = classicalLaurent b := (laurentAt hp).injective (em.trans ((laurentAt_classical hp b).trans eb).symm)
  have van : ∀ z : ℍ, order (i.f-f) z = ⊤ := by
    apply (cusp_zero_iff (f:=i.f-f) (Y:=Y-F) (fun z ↦ (i.modular.2.1 z).sub (fm z)) hp (ym.sub Fm)
      (fun z ↦ congrArg₂ (·-·) (val z) (v z))).mp
    filter_upwards [e,ev] with q t s
    exact sub_eq_zero.mpr (s.unique (same ▸ t))
  let H : Subgroup SL(2,ℤ) := {
                                 carrier := {g | modularGroupAction g i.value = i.value}
                                 one_mem' := by simp
                                 mul_mem' := fun {g h} hg hh ↦ by
                                   change modularGroupAction (g*h) i.value = _
                                   rw [map_mul]; exact (congrArg _ hh).trans hg
                                 inv_mem' := fun {g} hg ↦ by
                                   change modularGroupAction g⁻¹ i.value = i.value
                                   calc
                                     _ = modularGroupAction g⁻¹ (modularGroupAction g i.value) := congrArg _ hg.symm
                                     _ = (modularGroupAction (g⁻¹*g)) i.value := by rw [map_mul]; rfl
                                     _ = _ := by simp }
  have stab (g : SL(2,ℤ)) (invar : ∀ z : ℍ, f (g • z) = f z) : modularSlash g i.value = i.value := by
    apply (interiorGerm (⟨Complex.I,by simp⟩ : ℍ)).injective
    rw [modularSlash_value,interiorGerm_generator,interiorGerm_generator]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    let z : ℍ := ⟨Complex.I,by simp⟩
    have s := (slash_order (i.f-f) g z).trans (van (g • z))
    have fix : f ∣[(0:ℤ)] g = f := by
      funext t
      simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using invar t
    have sub_slash : (i.f-f) ∣[(0:ℤ)] g = (i.f ∣[(0:ℤ)] g) - (f ∣[(0:ℤ)] g) := by
      ext t
      simp [SL_slash_apply]
    rw [sub_slash, fix] at s
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp s,meromorphicOrderAt_eq_top_iff.mp (van z)] with q hs hv
    exact (sub_eq_zero.mp hs).trans (sub_eq_zero.mp hv).symm
  have wid : cuspWidth H ∣ n := by
    apply (width_dvd_iff H n).mpr
    intro g
    apply H.inv_mem_iff.mp
    change modularSlash _ i.value=i.value
    simpa using stab _ (fi g)
  obtain ⟨m,hm⟩ := exists_principal_fixed i.value
  have con : Gamma m ≤ H := fun g hg ↦ hm _ ((Gamma m).inv_mem hg)
  have principal := wohlfahrt_criterion H m.property con wid
  intro g hg
  have hgi := principal ((Gamma n).inv_mem hg)
  change modularSlash (g⁻¹)⁻¹ i.value=i.value at hgi
  simpa using hgi

end OggCES.CDT.WeakFields
