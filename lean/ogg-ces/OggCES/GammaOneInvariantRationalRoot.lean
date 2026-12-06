import OggCES.GammaOneRationalRadicals
import OggCES.GammaOneCongruenceRadicals

/-! # Rational descent of an invariant meromorphic root on X₁(N) -/

noncomputable section

namespace OggCES.J1.Fourier

open ModularCurve CongruenceSubgroup ModularForm UpperHalfPlane Function Filter PowerSeries
open OggCES.J0 CongruenceFourier PadicDisc TraceCongruence
open scoped MatrixGroups Topology

/-- A congruence period for an actual root of a rational function provides
an arithmetic Laurent representative at the chosen width of that root. -/
theorem cusp_root_in_field_of_period {N n t : ℕ} [NeZero N] (hn : 0 < n) (ht : 0 < t)
    (f : (x1FunctionField N)ˣ)
    (R : CuspRoot n ((towerRepresentative (towerEmbedding N f.val).val).f ∘ ofComplex))
    (fix : ∀ g ∈ Gamma t, ∀ z : ℍ, R.root ((g • z : ℍ) : ℂ) = R.root z) : R.inField := by
  let r : ℍ → ℂ := fun z ↦ R.root z
  have congruent : IsCongruenceMeromorphicFunction r := by
    refine ⟨⟨t, ht, fun g hg ↦ ?_⟩, fun z ↦ ?_, R.cusps⟩
    · funext z
      simpa only [r, SL_slash_apply, neg_zero, zpow_zero, mul_one] using fix g hg z
    · apply (R.normal.meromorphicOn (z : ℂ) z.im_pos).congr
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with q hq
      simp only [r, Function.comp_apply, ofComplex_apply_of_im_pos hq]
  obtain ⟨G, hG⟩ := exists_rational_expansion (fraction N f.val) ((map_ne_zero _).mpr f.ne_zero)
  obtain ⟨M⟩ := normalized_cusp_model N f hG
  let ι := Algebra.ofId ℚ ℂ
  let B := map (Rat.castHom ℚ) G
  let D := fun q : ℂ ↦ M.U (q^R.width)
  have hd : AnalyticAt ℂ D 0 := M.analytic.comp_of_eq (f := fun q : ℂ ↦ q^R.width)
    (analyticAt_id.pow _) (by simp [R.width_pos.ne'])
  have d0 : D 0 = 1 := by simp [D, R.width_pos.ne', M.normalized]
  have tay : map ι.toRingHom (expand R.width R.width_pos.ne' B) = taylorAtZero D := by
    rw [map_expand, show taylorAtZero D = _ from taylor_at_power M.analytic R.width_pos.ne', M.taylor]
    congr 1
  have lead : ι M.c = (M.c : ℂ) := by simpa only [Rat.cast_id] using map_ratCast ι M.c
  obtain ⟨Y, rep, _⟩ := root_in_field_at_width ι congruent hn R.width_pos R.germ R.meromorphic_germ
    R.at_infinity D hd d0 ((R.width : ℤ)*M.b) M.c M.nc _ tay (by
      filter_upwards [M.ordinary_power R] with q hq
      exact hq.trans (congrArg (fun v : ℂ ↦ q^((R.width : ℤ)*M.b)*v*D q) lead.symm))
  exact ⟨congruent, Y, rep⟩

/-- If an actual meromorphic root of a rational X₁(N)-function is invariant under
Γ₁(N), it descends up to a rational scalar. Its arithmetic Fourier expansion is
obtained from the equation of its germ at its own cusp width. -/
theorem rational_factor_of_invariant_root {N n : ℕ} [NeZero N] (hn : 0 < n)
    (f : (x1FunctionField N)ˣ)
    (R : CuspRoot n ((towerRepresentative (towerEmbedding N f.val).val).f ∘ ofComplex))
    (inv : ∀ g ∈ Gamma1 N, ∀ z : ℍ, R.root ((g • z : ℍ) : ℂ) = R.root z) :
    ∃ h : (x1FunctionField N)ˣ, ∃ c : ℚ, c ≠ 0 ∧ f.val = (c : x1FunctionField N)*h.val^n := by
  let a := (towerEmbedding N f.val).val
  let r : ℍ → ℂ := fun z ↦ R.root z
  have transforms (g : SL(2,ℤ)) (hg : g ∈ Gamma1 N) : r ∣[(0 : ℤ)] g = r := by
    funext z
    simpa only [r, SL_slash_apply, neg_zero, zpow_zero, mul_one] using inv g hg z
  obtain ⟨congruent, Y, rep⟩ := cusp_root_in_field_of_period hn (NeZero.pos N) f R (by
    intro g hg
    obtain ⟨aa, _, cc, dd⟩ := Gamma_mem.mp hg
    exact inv g ((Gamma1_mem N g).mpr ⟨aa, dd, cc⟩))
  let i : TowerGenerator := ⟨⟨R.width, R.width_pos⟩, r, congruent, Y.val, rep⟩
  have fixed : i.value ∈ slashFixed (Gamma1 N) := by
    intro g hg
    rw [modularSlash_value]
    exact TowerGenerator.value_eq_of_function_eq _ _ (transforms g hg)
  have raised : i.value^n = a := by
    let z : ℍ := ⟨Complex.I, by simp⟩
    apply (interiorGerm z).injective
    rw [map_pow, interiorGerm_generator]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [R.power z, mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t e ht
    change R.root ((ofComplex t : ℍ) : ℂ)^n = (towerRepresentative a).f (ofComplex t)
    simpa only [ofComplex_apply_of_im_pos ht, Pi.pow_apply, comp_apply] using e
  have na : a ≠ 0 := (map_ne_zero ((slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N))).mpr f.ne_zero
  have nz : i.value ≠ 0 := fun e ↦ na (raised.symm.trans (by rw [e, zero_pow hn.ne']))
  obtain ⟨b,c,hc,eqn⟩ := rational_radical_up_to_scalar hn i.value nz fixed f.val raised.symm
  have nb : b ≠ 0 := fun e ↦ f.ne_zero (eqn.trans (by rw [e,zero_pow hn.ne',mul_zero]))
  exact ⟨Units.mk0 b nb, c, hc, eqn⟩

end OggCES.J1.Fourier

