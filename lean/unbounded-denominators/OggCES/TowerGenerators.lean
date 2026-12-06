module

public import OggCES.MeromorphicArithmeticSlash

/-! Genuine meromorphic generators of the rational-exponent Fourier tower.
A common width identifies each finite family with elements of one Laurent field. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open Function Filter UpperHalfPlane ModularForm TraceCongruence LaurentEvaluation PowerSeries
open scoped Topology MatrixGroups

/-- Evaluation of the fraction-field presentation in classical Laurent series. -/
def classicalLaurent : Laurent →+* LaurentSeries ℂ :=
  IsFractionRing.lift (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ))

@[simp] theorem classicalLaurent_series (S : PowerSeries ℂ) :
    classicalLaurent (algebraMap _ Laurent S) = (S : LaurentSeries ℂ) :=
  IsFractionRing.lift_algebraMap _ _

theorem classicalLaurent_germ (t : ℤ) (c : ℂ) (S : PowerSeries ℂ) :
    classicalLaurent (laurent t c S) = PadicDisc.pack t (C c * S) := by
  simp only [laurent,map_mul,map_zpow₀,classicalLaurent_series,PadicDisc.pack,← RatFunc.single_zpow,
    HahnSeries.ofPowerSeries_X]

/-- Unlike existence of an arithmetic Laurent expansion, this identifies
the series in the analytic germ with the supplied fraction-field element. -/
theorem Represents.evaluates {w : ℕ} {f : ℍ → ℂ} {x : Laurent} (rep : Represents w f x) :
    ∃ Y : ℂ → ℂ, MeromorphicAt Y 0 ∧ (∀ z : ℍ, f z = Y (Periodic.qParam w z)) ∧
      ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates (classicalLaurent x) q (Y q) := by
  obtain ⟨Y,U,t,c,val,mU,_,values,_,rfl⟩ := rep
  refine ⟨Y,?_,val,?_⟩
  · apply (MeromorphicAt.meromorphicAt_congr values).mpr
    exact ((analyticAt_id.meromorphicAt.zpow t).mul (MeromorphicAt.const c 0)).mul mU.meromorphicAt
  · rw [classicalLaurent_germ]
    filter_upwards [values,PadicDisc.taylor_eval mU,self_mem_nhdsWithin] with q e tU nq
    rw [e,mul_assoc]
    apply PadicDisc.pack_eval (show q ≠ 0 from nq)
    simpa only [coeff_C_mul,mul_assoc] using tU.mul_left c

structure TowerGenerator where
  width : ℕ+
  f : ℍ → ℂ
  modular : IsCongruenceMeromorphicFunction f
  fourier : Laurent
  represents : Represents width f fourier

namespace TowerGenerator

/-- The value in the common ambient tower. -/
def value (i : TowerGenerator) : tower :=
  ⟨embedAt i.width.property i.fourier,mem_tower.mpr ⟨i.width,i.fourier,
    Subfield.subset_closure ⟨i.f,i.modular,i.represents⟩,rfl⟩⟩

theorem generate : Subfield.closure (Set.range value) = ⊤ := by
  let K := Subfield.closure (Set.range value)
  have H (w : ℕ+) : fieldAtWidth w ≤ (K.map tower.subtype).comap (embedAt w.property) := by
    apply Subfield.closure_le.mpr
    rintro t ⟨f,sf,rep⟩
    let i : TowerGenerator := ⟨w,f,sf,t,rep⟩
    exact ⟨value i,Subfield.subset_closure ⟨i,rfl⟩,rfl⟩
  apply top_unique
  intro t _
  obtain ⟨w,x,hx,e⟩ := mem_tower.mp t.property
  obtain ⟨v,hv,eq⟩ := H w hx
  exact (Subtype.ext (eq.trans e) : v = t) ▸ hv

/-- A chosen actual slash representative. Its function is prescribed, while
its width and its algebraic Fourier series may be chosen at the new cusp. -/
def slash (i : TowerGenerator) (g : SL(2,ℤ)) : TowerGenerator :=
  let w := (i.modular.2.2 g).choose
  let pos := (i.modular.2.2 g).choose_spec.1
  let par := (i.modular.2.2 g).choose_spec.2
  let repr := meromorphic_slash_representative i.modular i.width.property i.represents g pos par
  ⟨⟨w,pos⟩,i.f ∣[(0:ℤ)] g,congruence_slash i.modular g,repr.choose.val,repr.choose_spec⟩

@[simp] theorem slash_f (i : TowerGenerator) (g : SL(2,ℤ)) : (i.slash g).f = i.f ∣[(0:ℤ)] g := rfl

theorem at_divisible_width (i : TowerGenerator) {v : ℕ} (hv : 0 < v) (d : (i.width:ℕ) ∣ v) :
    ∃ x : Laurent, Represents v i.f x ∧ embedAt hv x = (i.value : PuiseuxAmbient) := by
  obtain ⟨r,eqn⟩ := d
  subst v
  have hr := Nat.pos_of_mul_pos_left hv
  exact ⟨_,i.represents.change_width i.width.property hr,embed_change i.width.property hr i.fourier⟩

theorem common_width {I : Type*} [Fintype I] (s : I → TowerGenerator) :
    ∃ (w : ℕ+) (x : I → Laurent), ∀ i, Represents w (s i).f (x i) ∧ embedAt w.property (x i) = ((s i).value : PuiseuxAmbient) := by
  classical
  let w := ∏ i, ((s i).width:ℕ)
  have hw : 0 < w := Finset.prod_pos fun i _ ↦ (s i).width.property
  choose x h using fun i ↦ (s i).at_divisible_width hw
    (Finset.dvd_prod_of_mem (fun i ↦ ((s i).width:ℕ)) (Finset.mem_univ i))
  exact ⟨⟨w,hw⟩,x,h⟩

end TowerGenerator
end OggCES.J0.CongruenceFourier
