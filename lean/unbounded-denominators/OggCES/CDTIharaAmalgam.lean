module

public import OggCES.CDTIharaReduction
public import OggCES.GammaZeroDescent
public import OggCES.TraceCongruence
public import Mathlib.GroupTheory.Goursat
public import Mathlib.GroupTheory.PushoutI

/-! The two integral embeddings of the Ihara edge for Γ(N), and the common
quotient on the amalgam obstructing surjectivity in CDT, Lemma 4.4.1. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Ihara
open OggCES.J0 Matrix ModularGroup CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups

theorem dilation_relation_mul {p : ℕ} {g h u v : SL(2,ℤ)} (hg : DilationRel p g h)
    (hu : DilationRel p u v) : DilationRel p (g*u) (h*v) := by
  obtain ⟨a,b,c,d⟩ := hg
  obtain ⟨e,f,i,j⟩ := hu
  unfold DilationRel
  change (h.val*v.val) 0 0 = (g.val*u.val) 0 0 ∧ _
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [a,b,c,d,e,f,i,j]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem dilation_relation_inv {p : ℕ} {g h : SL(2,ℤ)} (hg : DilationRel p g h) :
    DilationRel p g⁻¹ h⁻¹ := by
  obtain ⟨a,b,c,d⟩ := hg
  simp only [DilationRel, Matrix.SpecialLinearGroup.SL2_inv_expl]
  change h 1 1 = g 1 1 ∧ -(h 0 1) = (p:ℤ) * -(g 0 1) ∧
    -(g 1 0) = (p:ℤ) * -(h 1 0) ∧ h 0 0 = g 0 0
  simp [a,b,c,d]

/-- The edge recorded as the graph of `g ↦ diag(p,1) g diag(p,1)⁻¹` in
Γ(N) × Γ(N). Both entries are integral. -/
def edge (N p : ℕ) : Subgroup (Gamma N × Gamma N) where
  carrier := {x | DilationRel p x.1.val x.2.val}
  one_mem' := by simp [DilationRel]
  mul_mem' := fun ha hb ↦ dilation_relation_mul ha hb
  inv_mem' := fun ha ↦ dilation_relation_inv ha

/-- The inclusion and the conjugated inclusion into Γ(N). -/
def vertexMap {N p : ℕ} (i : Bool) : edge N p →* Gamma N :=
  (if i then MonoidHom.snd _ _ else MonoidHom.fst _ _).comp (edge N p).subtype

private theorem gamma_iff {N p : ℕ} (hcop : p.Coprime N) {g h : SL(2,ℤ)}
    (r : DilationRel p g h) : g ∈ Gamma N ↔ h ∈ Gamma N := by
  obtain ⟨a,b,c,d⟩ := r
  rw [Gamma_mem, Gamma_mem, a,b,c,d]
  push_cast
  have u : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have cancel (x : ZMod N) : (p:ZMod N)*x = 0 ↔ x = 0 := by
    simpa using (u.mul_right_inj (b := x) (c := 0))
  simp only [cancel]

/-- The first projection identifies the edge with the Γ₀(p) part of Γ(N). -/
theorem edge_first {N p : ℕ} (hp : 0 < p) (hcop : p.Coprime N) (g : Gamma N) :
    (∃ x : edge N p, vertexMap false x = g) ↔ g.val ∈ Gamma0 p := by
  constructor
  · rintro ⟨⟨⟨a,b⟩, hx⟩, ha⟩
    change a = g at ha
    subst g
    exact Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_,hx.2.2.1⟩)
  · intro hg
    obtain ⟨h, ⟨_,hr⟩, _⟩ := dilation_existsUnique (M := 1) hp g.val (by simpa using hg)
    exact ⟨⟨⟨g, ⟨h, (gamma_iff hcop hr).mp g.property⟩⟩, hr⟩, rfl⟩

/-- The conjugated projection identifies the edge with the subgroup of Γ(N)
whose upper-right entry vanishes modulo p. -/
theorem edge_second {N p : ℕ} (hp : 0 < p) (hcop : p.Coprime N) (h : Gamma N) :
    (∃ x : edge N p, vertexMap true x = h) ↔ (h.val 0 1 : ZMod p) = 0 := by
  constructor
  · rintro ⟨⟨⟨a,b⟩, hx⟩, hb⟩
    change b = h at hb
    subst h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨_,hx.2.1⟩
  · intro hb
    have hm : h.val ∈ descentSubgroup 1 p := ⟨Gamma0_mem.mpr (Subsingleton.elim _ _), hb⟩
    obtain ⟨g,_,hr⟩ := (mem_descentSubgroup_iff_lift hp.ne' _).mp hm
    exact ⟨⟨⟨⟨g, (gamma_iff hcop hr).mpr h.property⟩,h⟩,hr⟩, rfl⟩

/-- The monodromy quotient of bounded cusp width is realized by each of the
two actual degeneracy maps from the Ihara edge. -/
theorem vertex_surjective {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma N) (hn : cuspWidth H ∣ N)
    {Q : Type*} [Group Q] (f : Gamma N →* Q) (hf : Function.Surjective f)
    (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1) (i : Bool) :
    Function.Surjective (f.comp (vertexMap (p := p) i)) := by
  intro s
  obtain ⟨g,hg,hs⟩ := principal_lift hp hH hn f hf hk s
  have prime : p.Prime := Fact.out
  have cop := prime.coprime_iff_not_dvd.mpr hp
  cases i with
  | false =>
    obtain ⟨x,hx⟩ := (edge_first prime.pos cop g).mpr (Gamma0_mem.mpr (Gamma_mem.mp hg).2.2.1)
    exact ⟨x, (congrArg f hx).trans hs⟩
  | true =>
    obtain ⟨x,hx⟩ := (edge_second prime.pos cop g).mpr (Gamma_mem.mp hg).2.1
    exact ⟨x, (congrArg f hx).trans hs⟩

/-- The amalgam in the obstruction to independence of the two monodromy maps. -/
abbrev amalgam (N p : ℕ) := Monoid.PushoutI (vertexMap (N := N) (p := p))

/-- A proper image of the joint monodromy produces a nontrivial common quotient
of the monodromy group, realized as an actual quotient of the amalgam. The
restrictions on its two vertex groups factor through the specified `f`. -/
theorem amalgam_obstruction {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
    {H : Subgroup SL(2,ℤ)} (hH : H ≤ Gamma N) (hn : cuspWidth H ∣ N)
    {Q : Type*} [Group Q] (f : Gamma N →* Q) (hf : Function.Surjective f)
    (hk : ∀ h : H, f ⟨h.val,hH h.property⟩ = 1)
    (failure : ¬ Function.Surjective ((f.comp (vertexMap (p := p) false)).prod
      (f.comp (vertexMap (p := p) true)))) :
    ∃ (D : Subgroup Q) (_ : D.Normal), Nontrivial (Q ⧸ D) ∧
      ∃ (π : Bool → Q →* Q ⧸ D) (φ : amalgam N p →* Q ⧸ D),
        Function.Surjective φ ∧ ∀ i, Function.Surjective (π i) ∧
          φ.comp (Monoid.PushoutI.of i) = (π i).comp f := by
  let m (i : Bool) := f.comp (vertexMap (p := p) i)
  let I := ((m false).prod (m true)).range
  have components (i : Bool) := vertex_surjective hp hH hn f hf hk i
  have h1 : Function.Surjective (Prod.fst ∘ I.subtype) := by
    intro s
    obtain ⟨x,hx⟩ := components false s
    exact ⟨⟨_, x, rfl⟩, hx⟩
  have h2 : Function.Surjective (Prod.snd ∘ I.subtype) := by
    intro s
    obtain ⟨x,hx⟩ := components true s
    exact ⟨⟨_, x, rfl⟩, hx⟩
  let := Subgroup.normal_goursatFst h1
  let := Subgroup.normal_goursatSnd h2
  obtain ⟨e, he⟩ := Subgroup.goursat_surjective h1 h2
  let D := I.goursatSnd
  have ntr : Nontrivial (Q ⧸ D) := by
    by_contra! ht
    have top : I.goursatSnd = ⊤ := QuotientGroup.subgroup_eq_top_of_subsingleton D ht
    apply failure
    rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := components false a
    have v : (1, (m true x)⁻¹*b) ∈ I := (Subgroup.mem_goursatSnd).mp (top ▸ Subgroup.mem_top _)
    have u : (m false x,m true x) ∈ I := ⟨x,rfl⟩
    change (a,b) ∈ I
    change m false x = a at hx
    simpa only [Prod.mul_def, mul_one, mul_inv_cancel_left, hx] using I.mul_mem u v
  let π (i : Bool) : Q →* Q ⧸ D :=
    if i then QuotientGroup.mk' D else e.toMonoidHom.comp (QuotientGroup.mk' I.goursatFst)
  have compat (x : edge N p) : π false (m false x) = π true (m true x) := by
    have hg : ((QuotientGroup.mk' I.goursatFst) (m false x),
      (QuotientGroup.mk' I.goursatSnd) (m true x)) ∈ e.toMonoidHom.graph := by
      rw [← he]
      exact ⟨⟨_, x, rfl⟩, rfl⟩
    exact hg
  let v (i : Bool) := (π i).comp f
  have matchEdge (i : Bool) : (v i).comp (vertexMap (p := p) i) = (v false).comp (vertexMap false) := by
    cases i with
    | false => rfl
    | true => exact MonoidHom.ext fun x ↦ (compat x).symm
  let φ : amalgam N p →* Q ⧸ D := Monoid.PushoutI.lift v _ matchEdge
  have πsurj (i : Bool) : Function.Surjective (π i) := by
    cases i with
    | false => exact e.surjective.comp (QuotientGroup.mk'_surjective _)
    | true => exact QuotientGroup.mk'_surjective _
  have restrict (i : Bool) : φ.comp (Monoid.PushoutI.of i) = v i :=
    MonoidHom.ext fun x ↦ Monoid.PushoutI.lift_of (i := i) v _ matchEdge x
  refine ⟨D, inferInstance, ntr, π, φ, ?_, fun i ↦ ⟨πsurj i, restrict i⟩⟩
  intro s
  obtain ⟨g,hg⟩ := (πsurj false).comp hf s
  exact ⟨Monoid.PushoutI.of false g, (DFunLike.congr_fun (restrict false) g).trans hg⟩

/-- Dilation on the upper half-plane intertwines the two integral actions. -/
theorem dilation_smul {p : ℕ} (hp : 0 < p) {g h : SL(2,ℤ)}
    (rel : DilationRel p g h) (z : ℍ) :
    dilatePoint p hp (g • z) = h • dilatePoint p hp z := by
  obtain ⟨a,b,c,d⟩ := rel
  apply UpperHalfPlane.ext
  change (p:ℂ) * ((g • z : ℍ):ℂ) = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [dilatePoint, a,b,c,d]
  ring

private theorem dilate_surjective {p : ℕ} (hp : 0 < p) :
    Function.Surjective (dilatePoint p hp) := by
  intro z
  let w : ℍ := ⟨(z:ℂ)/p, by
    change 0 < ((z:ℂ) / ((p:ℝ):ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos z.im_pos (by exact_mod_cast hp)⟩
  refine ⟨w, UpperHalfPlane.ext ?_⟩
  change (p:ℂ)*((z:ℂ)/p) = z
  field_simp [show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne']

/-- Actual, pointwise equivalence between fixing f(pτ) by the first matrix and
fixing f(τ) by the conjugated matrix, in weight zero. -/
theorem fixed_dilate_iff {V : Type*} (F : ℍ → V) {p : ℕ} (hp : 0 < p)
    {g h : SL(2,ℤ)} (rel : DilationRel p g h) :
    g ∈ stabilizer (F ∘ dilatePoint p hp) ↔ h ∈ stabilizer F := by
  constructor
  · intro hF w
    obtain ⟨z, rfl⟩ := dilate_surjective hp w
    rw [← dilation_smul hp rel]
    exact hF z
  · intro hF z
    change F (dilatePoint p hp (g • z)) = _
    rw [dilation_smul hp rel]
    exact hF _

/-- Dilation carries an invariant of Γ(N) to an invariant of Γ(pN).
Conversely a dilated invariant of Γ(N) comes from an invariant of Γ(pN).
The second statement bounds the recovered level without a coprimality hypothesis. -/
theorem fixed_principal_dilation {V : Type*} (F : ℍ → V) {p : ℕ} (hp : 0 < p) (N : ℕ) :
    (Gamma N ≤ stabilizer F → Gamma (p*N) ≤ stabilizer (F ∘ dilatePoint p hp)) ∧
    (Gamma N ≤ stabilizer (F ∘ dilatePoint p hp) → Gamma (p*N) ≤ stabilizer F) := by
  have down := TraceCongruence.gamma_anti (dvd_mul_left N p)
  constructor
  · intro inv g hg
    obtain ⟨h, ⟨hs,hr⟩, _⟩ := dilation_existsUnique hp g (Gamma_le_Gamma0 _ hg)
    obtain ⟨a,b,_,d⟩ := Gamma_mem.mp (down hg)
    apply (fixed_dilate_iff F hp hr).mpr
    exact inv (Gamma_mem.mpr ⟨hr.1 ▸ a, by rw [hr.2.1,Int.cast_mul,b,mul_zero],
      Gamma0_mem.mp hs.1, hr.2.2.2 ▸ d⟩)
  · intro inv h hh
    obtain ⟨a,_,c,d⟩ := Gamma_mem.mp (down hh)
    have hb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma_mem.mp hh).2.1
    obtain ⟨k,hk⟩ := hb
    push_cast at hk
    have lift : h ∈ descentSubgroup N p := ⟨Gamma_le_Gamma0 _ (down hh),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨_,hk.trans (mul_assoc ..)⟩⟩
    obtain ⟨g,_,hr⟩ := (mem_descentSubgroup_iff_lift hp.ne' _).mp lift
    apply (fixed_dilate_iff F hp hr).mp
    apply inv
    have hgb : g 0 1 = (N:ℤ)*k := mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne')
      (hr.2.1.symm.trans (hk.trans (mul_assoc ..)))
    exact Gamma_mem.mpr ⟨hr.1 ▸ a,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k,hgb⟩,
      by rw [hr.2.2.1,Int.cast_mul,c,mul_zero], hr.2.2.2 ▸ d⟩

theorem dilated_congruence_iff {V : Type*} (F : ℍ → V) {p : ℕ} (hp : 0 < p) :
    (∃ N : ℕ, 0 < N ∧ Gamma N ≤ stabilizer (F ∘ dilatePoint p hp)) ↔
    ∃ N : ℕ, 0 < N ∧ Gamma N ≤ stabilizer F := by
  constructor <;> rintro ⟨N, hN, h⟩
  · exact ⟨p*N, Nat.mul_pos hp hN, (fixed_principal_dilation F hp N).2 h⟩
  · exact ⟨p*N, Nat.mul_pos hp hN, (fixed_principal_dilation F hp N).1 h⟩

end OggCES.CDT.Ihara
