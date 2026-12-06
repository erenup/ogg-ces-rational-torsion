import OggCES.DyadicCongruenceProjection
import OggCES.DyadicHilbertDescent
import OggCES.DyadicModularSchur

/-! # The translation test and eigenfunction in dyadic descent -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup
open scoped MatrixGroups
attribute [local instance] Units.mulDistribMulActionRight

def levelTranslation (M : ℕ) : Gamma0 M :=
  ⟨ModularGroup.T,by rw [Gamma0_mem]; simp [ModularGroup.T]⟩

theorem projective_generation {r e M m : ℕ} [hp : Fact r.Prime] (he : 0<e) (dvd : M∣m)
    (cop : r.Coprime m) (S : Subgroup (projectiveProduct r e M m)) (hB : borelProduct he M m ≤ S)
    (hT : levelProjection r e M m (levelTranslation M)∈S) : S=⊤ := by
  let ρ := levelProjection r e M m
  let H := S.comap ρ
  have inside : Gamma0 M ≤ H.map (Gamma0 M).subtype := by
    conv_lhs => rw [← gamma0_generated_by_translation M r hp.out]
    rw [Subgroup.closure_le]
    rintro g (rfl|hg)
    · exact ⟨levelTranslation M,hT,rfl⟩
    · exact ⟨⟨g,hg.1⟩,hB ((levelProjection_mem_borel he ⟨g,hg.1⟩).mpr hg),rfl⟩
  apply top_unique
  intro q _
  obtain ⟨g,rfl⟩ := levelProjection_surjective he dvd cop q
  obtain ⟨h,hh,eqn⟩ := inside g.property
  exact (show h=g from Subtype.ext eqn) ▸ hh

private def squareRatios {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (x : Lˣ) :
    Subgroup G where
  carrier := {g | ∃ y : Lˣ, y^2=g • x/x}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro g h ⟨v,hv⟩ ⟨w,hw⟩
    refine ⟨(g • w)*v,?_⟩
    rw [mul_pow,← smul_pow',hw,hv,smul_div',mul_smul]
    simp
  inv_mem' := by
    rintro g ⟨v,hv⟩
    refine ⟨(g⁻¹ • v)⁻¹,?_⟩
    rw [inv_pow,← smul_pow',hv,smul_div',inv_smul_smul,inv_div]

/-- Steps 1 and 2 for the finite projective group at the paper's level.
Its presentation, cohomological restriction and Hilbert 90 are discharged
in the proof. Only the translation ratio has to be supplied as a square. -/
theorem modular_eigenfunction_times_square {r e M m : ℕ} [hp : Fact r.Prime] (odd : Odd r)
    (he : 0<e) (hm : 0 < m) (dvd : M∣m) (four : 4∣m) (cop : r.Coprime m)
    {L : Type*} [Field L] [MulSemiringAction (projectiveProduct r e M m) L]
    [FaithfulSMul (projectiveProduct r e M m) L]
    (i : Mu →* Lˣ) (inj : Function.Injective i) (sign : i muSign= -1)
    (fixed : ∀ (g : projectiveProduct r e M m) a, g • i a=i a)
    (x : Lˣ) (translation : ∃ y : Lˣ, y^2=levelProjection r e M m (levelTranslation M) • x/x)
    (eigen : ∀ h : borelProduct (r:=r) he M m, ∃ a : Mu, i a=h.val • x/x) :
    ∃ (v k : Lˣ) (θ : projectiveProduct r e M m →* Mu), x=v*k^2 ∧ ∀ g, g • v=i (θ g)*v := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (r^e) := ⟨(pow_pos hp.out.pos _).ne'⟩
  have allSquares : squareRatios (G:=projectiveProduct r e M m) x=⊤ := by
    apply projective_generation he dvd cop _ _ translation
    intro h hh
    obtain ⟨a,ha⟩ := eigen ⟨h,hh⟩
    obtain ⟨b,hb⟩ := mu_has_roots a 2 (by decide)
    exact ⟨i b,by rw [← map_pow,hb,ha]⟩
  exact eigenfunction_times_square _ i inj sign fixed (primitive_of_borel_restriction odd he M m four) x
    (fun g ↦ (show g∈squareRatios (G:=projectiveProduct r e M m) x from allSquares ▸ Subgroup.mem_top _)) eigen

end OggCES.J0.DyadicCohomology

