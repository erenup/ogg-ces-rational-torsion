import OggCES.CDTBoundedFormGerm

/-! A fixed global meromorphic function realizing an arithmetic Fourier value
at infinity. Equal Fourier values have equal interior meromorphic germs at
every point. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence J0.LaurentEvaluation J0.AnalyticPoles
  UpperHalfPlane ModularForm Filter Function
open scoped Topology MatrixGroups Manifold

def InteriorEqual (f g : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, (f ∘ ofComplex) =ᶠ[𝓝[≠] (z:ℂ)] g ∘ ofComplex

def GermInvariant (H : Subgroup SL(2,ℤ)) (f : ℍ → ℂ) : Prop :=
  ∀ s ∈ H, InteriorEqual (fun z ↦ f (s • z)) f

def FunctionRealizes (f : ℍ → ℂ) (x : PuiseuxAmbient) : Prop :=
  (∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ)) ∧ ∃ a : ℕ+,
    ∀ W : ℕ, ∀ hp : 0<W, (a:ℕ) ∣ W → ∃ (Y : ℂ → ℂ) (u : LaurentSeries ℂ),
      MeromorphicAt Y 0 ∧ (∀ z : ℍ, f z=Y (Periodic.qParam W z)) ∧ CuspEval u Y ∧ laurentAt hp u=x

theorem FunctionRealizes.of_rep {a : ℕ+} {A : Laurent} {f : ℍ → ℂ}
    (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ)) (rep : Represents a f A) :
    FunctionRealizes f (embedAt a.property A) := by
  refine ⟨mer,a,?_⟩
  rintro W hp ⟨r,rfl⟩
  have hr : 0<r := Nat.pos_of_mul_pos_left hp
  obtain ⟨Y,ym,val,ev⟩ := (rep.change_width a.property hr).evaluates
  exact ⟨Y,_,ym,val,ev,(laurentAt_classical hp _).trans (embed_change a.property hr A)⟩

theorem FunctionRealizes.generator (i : TowerGenerator) : FunctionRealizes i.f i.value.val :=
  .of_rep i.modular.2.1 i.represents

theorem BoundedForm.realizes {n : ℕ} (a : BoundedForm n) : FunctionRealizes a.f a.value := by
  obtain ⟨u,rep,eqn⟩ := a.exact_cusp
  exact eqn ▸ (FunctionRealizes.of_rep (a:=a.h) (fun z ↦
    ((UpperHalfPlane.mdifferentiable_iff.mp a.modular.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt) rep)

theorem FunctionRealizes.constant (c : ℂ) : FunctionRealizes (fun _ ↦ c) (HahnSeries.C c) := by
  exact ⟨fun _ ↦ MeromorphicAt.const _ _,1,fun W hp _ ↦
    ⟨fun _ ↦ c,HahnSeries.C c,MeromorphicAt.const _ _,fun _ ↦ rfl,
      Eventually.of_forall (fun q ↦ eval_C c q),laurentAt_C hp c⟩⟩

theorem FunctionRealizes.binary {f g : ℍ → ℂ} {x y : PuiseuxAmbient}
    (hf : FunctionRealizes f x) (hg : FunctionRealizes g y)
    (op : ℂ → ℂ → ℂ) (lop : LaurentSeries ℂ → LaurentSeries ℂ → LaurentSeries ℂ)
    (hop : PuiseuxAmbient → PuiseuxAmbient → PuiseuxAmbient)
    (reg : ∀ {a b : ℂ → ℂ} {q : ℂ}, MeromorphicAt a q → MeromorphicAt b q →
      MeromorphicAt (fun t ↦ op (a t) (b t)) q)
    (evop : ∀ {A B : LaurentSeries ℂ} {q a b : ℂ}, q≠0 → Evaluates A q a → Evaluates B q b →
      Evaluates (lop A B) q (op a b))
    (embed : ∀ {W : ℕ} (hp : 0<W) (A B), laurentAt hp (lop A B) = hop (laurentAt hp A) (laurentAt hp B)) :
    FunctionRealizes (fun z ↦ op (f z) (g z)) (hop x y) := by
  obtain ⟨fm,a,ha⟩ := hf
  obtain ⟨gm,b,hb⟩ := hg
  refine ⟨fun z ↦ reg (fm z) (gm z),a*b,fun W hp dv ↦ ?_⟩
  obtain ⟨F,A,Fm,fv,ef,ea⟩ := ha W hp ((dvd_mul_right (a:ℕ) (b:ℕ)).trans dv)
  obtain ⟨G,B,Gm,gv,eg,eb⟩ := hb W hp ((dvd_mul_left (b:ℕ) (a:ℕ)).trans dv)
  exact ⟨fun q ↦ op (F q) (G q),lop A B,reg Fm Gm,fun z ↦ congrArg₂ op (fv z) (gv z),by
    filter_upwards [ef,eg,self_mem_nhdsWithin] with q h k nq
    exact evop (show q≠0 from nq) h k,by rw [embed,ea,eb]⟩

theorem FunctionRealizes.neg {f : ℍ → ℂ} {x : PuiseuxAmbient} (hf : FunctionRealizes f x) :
    FunctionRealizes (-f) (-x) := by
  obtain ⟨fm,a,ha⟩ := hf
  refine ⟨fun z ↦ (fm z).neg,a,fun W hp dv ↦ ?_⟩
  obtain ⟨F,A,Fm,v,e,em⟩ := ha W hp dv
  refine ⟨-F,-A,Fm.neg,fun z ↦ congrArg Neg.neg (v z),?_,by rw [map_neg,em]⟩
  filter_upwards [e] with q hq
  have zero : Evaluates 0 q 0 := by simpa using eval_C 0 q
  simpa using zero.sub hq

theorem FunctionRealizes.inv {f : ℍ → ℂ} {x : PuiseuxAmbient} (hf : FunctionRealizes f x) :
    FunctionRealizes (f⁻¹) x⁻¹ := by
  obtain ⟨fm,a,ha⟩ := hf
  refine ⟨fun z ↦ (fm z).inv,a,fun W hp dv ↦ ?_⟩
  obtain ⟨F,A,Fm,v,e,em⟩ := ha W hp dv
  exact ⟨F⁻¹,A⁻¹,Fm.inv,fun z ↦ congrArg Inv.inv (v z),eval_inv Fm e,by rw [map_inv₀,em]⟩

theorem FunctionRealizes.interiorEqual {f g : ℍ → ℂ} {x : PuiseuxAmbient}
    (hf : FunctionRealizes f x) (hg : FunctionRealizes g x) : InteriorEqual f g := by
  obtain ⟨fm,a,ha⟩ := hf
  obtain ⟨gm,b,hb⟩ := hg
  let hp := Nat.mul_pos a.property b.property
  obtain ⟨F,A,Fm,fv,ef,ea⟩ := ha _ hp (dvd_mul_right _ _)
  obtain ⟨G,B,Gm,gv,eg,eb⟩ := hb _ hp (dvd_mul_left _ _)
  have same := (laurentAt hp).injective (ea.trans eb.symm)
  have all : ∀ z : ℍ, order (f-g) z = ⊤ := by
    apply (cusp_zero_iff (f:=f-g) (Y:=F-G) (fun z ↦ (fm z).sub (gm z)) hp (Fm.sub Gm)
      (fun z ↦ congrArg₂ (·-·) (fv z) (gv z))).mp
    filter_upwards [ef,eg] with q e h
    exact sub_eq_zero.mpr (e.unique (same ▸ h))
  exact fun z ↦ (meromorphicOrderAt_eq_top_iff.mp (all z)).mono fun _ h ↦ sub_eq_zero.mp h

theorem InteriorEqual.transform {f g : ℍ → ℂ} (eqn : InteriorEqual f g) (s : SL(2,ℤ)) :
    InteriorEqual (fun z ↦ f (s • z)) (fun z ↦ g (s • z)) := by
  intro z
  have e : order (f-g) (s • z) = ⊤ := meromorphicOrderAt_eq_top_iff.mpr ((eqn _).mono
    fun _ h ↦ sub_eq_zero.mpr h)
  have van := (slash_order (f-g) s z).trans e
  have sub_slash : (f-g) ∣[(0:ℤ)] s = (f ∣[(0:ℤ)] s) - (g ∣[(0:ℤ)] s) := by
    ext t
    simp [SL_slash_apply]
  rw [sub_slash] at van
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp van] with q h
  simpa only [Function.comp_apply,Pi.sub_apply,SL_slash_apply,neg_zero,zpow_zero,mul_one] using sub_eq_zero.mp h

theorem stabilizer_of_germInvariant {H : Subgroup SL(2,ℤ)} {f g : ℍ → ℂ}
    {x : PuiseuxAmbient} (rf : FunctionRealizes f x) (rg : FunctionRealizes g x)
    (hol : MDiff f) (inv : GermInvariant H g) : H ≤ stabilizer f := by
  have eqn := rf.interiorEqual rg
  intro s hs z
  have e := ((eqn.transform s z).trans (inv s hs z)).trans (eqn z).symm
  have hol' : MDiff (fun w : ℍ ↦ f (s • w)) := hol.comp
    (mdifferentiable_smul (g:=s) (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ s).det:ℝ); simp))
  have cts {v : ℍ → ℂ} (h : MDiff v) := ((UpperHalfPlane.mdifferentiable_iff.mp h).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).continuousAt
  simpa only [Function.comp_apply,ofComplex_apply] using
    tendsto_nhds_unique_of_eventuallyEq (cts hol').continuousWithinAt (cts hol).continuousWithinAt e

end OggCES.CDT.WeakFields
