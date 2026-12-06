import OggCES.GammaOneArchimedeanOrders
import OggCES.FiniteRootBounds

/-! # Meromorphic roots and their cusp parameters for an actual X₁ radicand -/

noncomputable section

namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open Filter UpperHalfPlane WithZero
open scoped Topology MatrixGroups

/-- Divisibility of interior orders on the congruence tower gives a global meromorphic root,
a finite-index stabilizer, meromorphy at its cusps and an actual positive cusp width. -/
theorem cuspRoot_of_tower_orders {n : ℕ} (hn : 0 < n) (x : tower) (nx : x ≠ 0)
    (orders : ∀ z : ℍ, (n : ℤ) ∣ -log (towerValuation z x)) :
    Nonempty (PadicDisc.CuspRoot n ((towerRepresentative x).f ∘ ofComplex)) := by
  let i := towerRepresentative x
  let F := i.f ∘ ofComplex
  have mer (z : ℂ) (hz : 0 < z.im) : MeromorphicAt F z := i.modular.2.1 ⟨z, hz⟩
  have finite (z : ℍ) : meromorphicOrderAt F (z : ℂ) ≠ ⊤ := by
    intro h
    have eqn := towerValuation_generator i z
    rw [show i.value = x from representative_value x] at eqn
    exact (map_ne_zero _).mpr nx (eqn.trans (by rw [show AnalyticPoles.order i.f z = ⊤ from h]; rfl))
  have divs (z : ℍ) : (n : ℤ) ∣ (meromorphicOrderAt F (z : ℂ)).untop₀ := by
    have h := orders z
    rw [← show i.value = x from representative_value x, towerValuation_generator] at h
    change (n : ℤ) ∣ -log (DiscCenter.expNegOrder (meromorphicOrderAt F (z : ℂ))) at h
    rw [← WithTop.coe_untop₀_of_ne_top (finite z), DiscCenter.expNegOrder_coe, log_exp, neg_neg] at h
    exact h
  have root : LargePrime.AnalyticRoot n F :=
    exists_meromorphic_root_upperHalfPlane mer (fun z hz ↦ finite ⟨z,hz⟩) hn (fun z hz ↦ divs ⟨z,hz⟩)
  have base : TraceCongruence.IsCongruenceMeromorphicFunction (fun z : ℍ ↦ F z) := by
    simpa only [F, Function.comp_apply, ofComplex_apply] using i.modular
  let w : ℍ := ⟨Complex.I, by simp⟩
  have h := mer (w : ℂ) w.im_pos
  have points := (h.eventually_analyticAt.and ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero h).mp (finite w))).and
    (mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos))
  obtain ⟨v, ⟨hv, nonzero⟩, pos⟩ := points.exists
  exact PadicDisc.root_with_width hn root base ⟨⟨v, pos⟩, hv, nonzero⟩

/-- Ordinary and translated roots exist meromorphically, in some finite-index groups,
for every rational X₁ function with divisible geometric open divisor. -/
theorem cuspRoots_of_geometric_divisor (N n r : ℕ) [NeZero N] (hn : 0 < n) (hr : 0 < r)
    (f : (x1FunctionField N)ˣ) (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (n : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val)) :
    let a := (towerEmbedding N f.val).val
    let t := rationalShift hr a / a
    Nonempty (PadicDisc.CuspRoot n ((towerRepresentative a).f ∘ ofComplex)) ∧
      Nonempty (PadicDisc.CuspRoot n ((towerRepresentative t).f ∘ ofComplex)) := by
  let a := (towerEmbedding N f.val).val
  have na : a ≠ 0 := (map_ne_zero ((slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N))).mpr f.ne_zero
  have nt : rationalShift hr a ≠ 0 := (map_ne_zero _).mpr na
  have ord : ∀ z : ℍ, (n : ℤ) ∣ -log (towerValuation z a) := interior_orders_of_geometric N n f.val orders
  refine ⟨cuspRoot_of_tower_orders hn a na ord, cuspRoot_of_tower_orders hn _ (div_ne_zero nt na) ?_⟩
  intro z
  have shift := towerValuation_divide hr (rationalShift hr a) (dilatePoint r hr z)
  rw [divide_shift, divide_dilatePoint, towerValuation_slash, towerValuation_divide] at shift
  rw [map_div₀, log_div ((map_ne_zero _).mpr nt) ((map_ne_zero _).mpr na), ← shift]
  simpa only [neg_sub, neg_sub_neg] using dvd_sub (ord (dividePoint hr (ModularGroup.T • dilatePoint r hr z))) (ord z)

end OggCES.J1.Cuspidal
