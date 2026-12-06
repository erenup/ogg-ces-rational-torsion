module

public import OggCES.GammaZeroTowerFixedField
public import OggCES.TowerConstants
public import OggCES.OrbitReciprocity

/-! All classical j-orbit fields embedded at their actual widths in the
same arithmetic Fourier tower. Coefficient conjugation commutes with this
embedding, including on germs with poles. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open PowerSeries Filter UpperHalfPlane Function ModularForm TraceCongruence LaurentEvaluation
open scoped MatrixGroups Topology

def laurentAt {w : ℕ} (hw : 0 < w) : LaurentSeries ℂ →+* PuiseuxAmbient :=
  IsFractionRing.lift (series_injective hw)

theorem laurentAt_series {w : ℕ} (hw : 0 < w) (S : PowerSeries ℂ) :
    laurentAt hw (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) S) = seriesAt hw S :=
  IsFractionRing.lift_algebraMap _ _

theorem laurentAt_classical {w : ℕ} (hw : 0 < w) (x : Laurent) :
    laurentAt hw (classicalLaurent x) = embedAt hw x := by
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) x
  simp only [map_div₀, classicalLaurent_series, embed_series]
  exact congrArg₂ (·/·) (laurentAt_series hw A) (laurentAt_series hw B)

theorem laurentAt_galois {w : ℕ} (hw : 0 < w) (σ : ℂ ≃+* ℂ) (x : LaurentSeries ℂ) :
    coefficientEquiv σ (laurentAt hw x) = laurentAt hw (FourierGalois.act ℂ σ x) := by
  have acts (S : PowerSeries ℂ) : FourierGalois.act ℂ σ (algebraMap _ (LaurentSeries ℂ) S) =
      algebraMap (PowerSeries ℂ) _ (S.map σ.toRingHom) := by
    ext n
    change σ ((S : LaurentSeries ℂ).coeff n) = (((S.map σ.toRingHom) : LaurentSeries ℂ).coeff n)
    simp only [coeff_coe]
    split_ifs <;> simp
  have comm (S : PowerSeries ℂ) : coefficientEquiv σ (seriesAt hw S) = seriesAt hw (S.map σ.toRingHom) := by
    ext a
    change σ ((seriesAt hw S).coeff a) = _
    by_cases ha : ∃ n : ℕ, (n:ℚ)/w = a
    · obtain ⟨n,rfl⟩ := ha
      simp only [series_coeff, coeff_map]
      rfl
    · have no : ∀ n : ℕ, (n:ℚ)/w ≠ a := by simpa using ha
      rw [series_coeff_zero hw _ _ no, series_coeff_zero hw _ _ no, map_zero]
  obtain ⟨A,B,_,rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries ℂ) x
  simp only [map_div₀, acts, laurentAt_series, comm]

private theorem parameter_N {N : ℕ} (hn : 0 < N) (g : SL(2,ℤ)) :
    MeromorphicInParameter N ((dilatedJGenerator N hn).f ∣[(0:ℤ)] g) := by
  let s := (split_nonempty N hn g).some
  let c := Periodic.qParam 1 ((s.t : ℂ)/s.k)
  let m := dilatedCuspOrder N N g
  have per : (N:ℤ) ∣ (N:ℤ)*(g 1 0)^2 := dvd_mul_right _ _
  have hm : m ≠ 0 := by
    intro z
    have e := s.exponent_mul per
    change m * s.k = N*s.a at e
    exact (Nat.mul_ne_zero hn.ne' s.apos.ne') (by simpa [z] using e.symm)
  let t := fun q : ℂ ↦ c*q^m
  have at0 : AnalyticAt ℂ t 0 := analyticAt_const.mul (analyticAt_id.pow m)
  have extJ : AnalyticAt ℂ analyticJUnit (t 0) := by simpa [t, hm] using analyticJUnit_analytic
  refine ⟨fun q ↦ analyticJUnit (t q) / t q, (extJ.comp (f := t) at0).meromorphicAt.div at0.meromorphicAt, ?_⟩
  intro z
  simp only [SL_slash_apply, neg_zero, zpow_zero, mul_one]
  change analyticJ (dilatePoint N hn (g • z)) = _
  rw [analyticJ_dilate_split N hn g s z, analyticJ_eq_unit_div_q, s.q_arg per hn]

/-- The ambient Fourier series of a classical branch is exactly the tower
value obtained by the modular action on j(Nz). -/
theorem laurentAt_branch {N : ℕ} (hn : 0 < N) (c : GammaZeroCosets N) :
    laurentAt hn (OrbitReciprocity.expansion hn c) =
      (modularSlash c.out⁻¹ (dilatedJGenerator N hn).value).val := by
  let i := dilatedJGenerator N hn
  let g := c.out⁻¹
  obtain ⟨x,hx⟩ := meromorphic_slash_representative i.modular i.width.property i.represents
    g hn (parameter_N hn g)
  let j : TowerGenerator := ⟨⟨N,hn⟩, i.f ∣[(0:ℤ)] g, congruence_slash i.modular g, x.val, hx⟩
  have sj : (i.slash g).value = j.value := TowerGenerator.value_eq_of_function_eq _ _ rfl
  have val (z : ℍ) : j.f z = analyticJBranch hn c z := by
    simp [j, i, g, SL_slash_apply, dilatedJGenerator, analyticJBranch]
  obtain ⟨Y,_,atY,ev⟩ := hx.evaluates
  have same : OrbitReciprocity.expansion hn c = classicalLaurent x.val := by
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_germ
    filter_upwards [ev, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q eq nz small
    have posR : (0:ℝ) < N := by exact_mod_cast hn
    have pos := Periodic.im_invQParam_pos_of_norm_lt_one posR (mem_ball_zero_iff.mp small) nz
    let z := ofComplex (Periodic.invQParam N q)
    have qz : Periodic.qParam N z = q := by
      simpa [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv posR.ne' nz
    have fz : analyticJBranch hn c z = Y q := (val z).symm.trans ((atY z).trans (congrArg Y qz))
    have eq' := OrbitReciprocity.evaluates_expansion hn c z
    rw [qz, fz] at eq'
    simpa only [sub_self] using eq'.sub eq
  change _ = (modularSlash g i.value).val
  rw [modularSlash_value, sj, same, laurentAt_classical]
  rfl

/-- The arithmetic action on all branches after embedding them in the
common tower acts on each phase by the cyclotomic character. -/
theorem modularBranch_galois {N : ℕ} (hn : 0 < N) (σ : ℂ ≃ₐ[ℚ] ℂ) (c : GammaZeroCosets N) :
    coefficientEquiv σ.toRingEquiv ((modularSlash c.out⁻¹ (dilatedJGenerator N hn).value).val) =
      (modularSlash (OrbitReciprocity.permutation hn σ c).out⁻¹ (dilatedJGenerator N hn).value).val := by
  rw [← laurentAt_branch, ← laurentAt_branch, laurentAt_galois, OrbitReciprocity.expansion_permutation]

end OggCES.J0.CongruenceFourier
