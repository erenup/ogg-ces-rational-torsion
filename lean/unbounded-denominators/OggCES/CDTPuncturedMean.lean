module
public import OggCES.CDTLogDerivative
public import OggCES.CDTMeanBootstrap

/-! Mean growth of unramified disk maps omitting the N-th roots of unity.
The logarithmic-derivative estimates are iterated on an interior disk. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Set Function Filter Metric Real Complex
open scoped Topology

private def unitLogDer (g : ℂ → ℂ) := deriv g / g

private theorem unitLogDer_cont {g : ℂ → ℂ} {U : Set ℂ} (h : AnalyticOnNhd ℂ g U)
    (nz : ∀ z ∈ U, g z ≠ 0) : ContinuousOn (unitLogDer g) U :=
  h.deriv.continuousOn.div h.continuousOn nz

private theorem compare_mean {f h : ℂ → ℂ} {r : ℝ} (fc : ContinuousOn f (sphere 0 |r|))
    (hc : ContinuousOn h (sphere 0 |r|)) (le : ∀ z ∈ sphere 0 |r|, ‖f z‖ ≤ ‖h z‖) :
    proximity r f ≤ proximity r h :=
  circleAverage_mono (proximity_integrable fc) (proximity_integrable hc) fun z hz ↦
    Real.log_le_log (zero_lt_one.trans_le (le_max_left ..)) (max_le_max_left _ (le z hz))

private theorem unitLogDer_mean {g : ℂ → ℂ} {r R X : ℝ} (hr : 0 ≤ r) (gap : r < R) (cap : R ≤ 1)
    (h : AnalyticOnNhd ℂ g (closedBall 0 R)) (nz : ∀ z ∈ closedBall 0 R, g z ≠ 0)
    (g0 : g 0 = 1) (major : proximity R g ≤ X) :
    proximity r (unitLogDer g) ≤ Real.log (10*Real.exp 2*(1+X)/(R-r)^2) := by
  have inc : sphere (0:ℂ) |r| ⊆ closedBall 0 R := by
    rw [abs_of_nonneg hr]; exact sphere_subset_closedBall.trans (closedBall_subset_closedBall gap.le)
  have x0 := (proximity_nonneg R g).trans major
  have dg := sub_pos.mpr gap
  have atLeastOne : 1 ≤ 10*Real.exp 2*(1+X)/(R-r)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos dg)).mpr
    have e := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)
    have sq : (R-r)^2 ≤ 1 := pow_le_one₀ dg.le (by linarith)
    nlinarith [mul_nonneg ((Real.exp_pos 2).le) x0]
  apply circleAverage_mono_on_of_le_circle (proximity_integrable ((unitLogDer_cont h nz).mono inc))
  intro z hz
  have rz : ‖z‖ = r := by simpa [mem_sphere_iff_norm,abs_of_nonneg hr] using hz
  have est := logDerivative_norm_le hr gap cap rz.le h nz g0
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left ..)) (max_le atLeastOne _)
  exact est.trans (by gcongr)

private theorem degree_mean_inequality (N : ℕ) (n : 0 < N) (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (f0 : f 0 = 0)
    (fd : ∀ z ∈ closedBall 0 r, deriv f z ≠ 0) (slope : 1 ≤ ‖deriv f 0‖)
    (avoids : ∀ z ∈ closedBall 0 r, f z ^ N ≠ 1) :
    N * proximity r f ≤ proximity r f + 4*Real.log 2 +
      proximity r (unitLogDer (1-f^N)) + proximity r (unitLogDer (1-f)) := by
  let H := (1-f^N)
  let G := (1-f)
  let P := f^N / H
  have hn : AnalyticOnNhd ℂ H (closedBall 0 |r|) := by
    rw [abs_of_nonneg hr]
    exact fun w hw ↦ analyticAt_const.sub ((hf w hw).pow N)
  have hg : AnalyticOnNhd ℂ G (closedBall 0 |r|) := by
    rw [abs_of_nonneg hr]
    exact fun w hw ↦ analyticAt_const.sub (hf w hw)
  have nz (w : ℂ) (hw : w ∈ closedBall 0 |r|) : H w ≠ 0 := sub_ne_zero.mpr
    (avoids w (by simpa [abs_of_nonneg hr] using hw)).symm
  have ng (w : ℂ) (hw : w ∈ closedBall 0 |r|) : G w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eqn
    change (1:ℂ) = f w at eqn
    exact avoids w (by simpa [abs_of_nonneg hr] using hw) (by rw [← eqn,one_pow])
  have base : AnalyticOnNhd ℂ f (closedBall 0 |r|) := by simpa [abs_of_nonneg hr] using hf
  have nd (w : ℂ) (hw : w ∈ closedBall 0 |r|) : deriv f w ≠ 0 := fd w (by simpa [abs_of_nonneg hr] using hw)
  have c := base.continuousOn.mono sphere_subset_closedBall
  have hc := hn.continuousOn.mono sphere_subset_closedBall
  have gc := hg.continuousOn.mono sphere_subset_closedBall
  have nc := fun w (hw : w ∈ sphere (0:ℂ) |r|) ↦ nz w (sphere_subset_closedBall hw)
  have pc : ContinuousOn P (sphere 0 |r|) := (c.pow N).div hc nc
  have he : proximity r H⁻¹ = proximity r H := by
    rw [proximity_inv_unit hn nz]
    simp [H,f0,n.ne']
  have h1 : N*proximity r f ≤ Real.log 2 + proximity r H := by
    have h := proximity_one_sub hc
    simpa [H,proximity_pow] using h
  have h2 : proximity r H⁻¹ ≤ Real.log 2 + proximity r P := by
    apply (compare_mean (hc.inv₀ nc) (continuousOn_const.sub (pc.neg)) _).trans
      ((proximity_one_sub pc.neg).trans_eq _)
    · intro w hw
      have eq : (H w)⁻¹ = 1-(-P w) := by
        change (1-f w^N)⁻¹ = 1-(-(f w^N/(1-f w^N)))
        field_simp [show 1-f w^N ≠ 0 from nc w hw]
        ring
      exact (congrArg norm eq).le
    · simp [proximity,logSize]
  let M := f/G
  let U := unitLogDer G
  have hnG := fun w (hw : w ∈ sphere (0:ℂ) |r|) ↦ ng w (sphere_subset_closedBall hw)
  have cm : ContinuousOn M (sphere 0 |r|) := c.div gc hnG
  have dG (w : ℂ) (hw : w ∈ closedBall 0 |r|) : deriv G w = -(deriv f w) := by
    change deriv ((fun _ ↦ (1:ℂ)) - f) w = _
    rw [deriv_sub (differentiableAt_const _) (base w hw).differentiableAt,deriv_const,zero_sub]
  have un (w : ℂ) (hw : w ∈ closedBall 0 |r|) : U w ≠ 0 := by
    change deriv G w / G w ≠ 0
    rw [dG w hw]
    exact div_ne_zero (neg_ne_zero.mpr (nd w hw)) (ng w hw)
  have hu : AnalyticOnNhd ℂ U (closedBall 0 |r|) := fun w hw ↦ (hg.deriv w hw).div (hg w hw) (ng w hw)
  have uc := (hu.continuousOn.inv₀ un).mono sphere_subset_closedBall
  have lc := (unitLogDer_cont hn nz).mono sphere_subset_closedBall
  have h3 : proximity r P ≤ proximity r (unitLogDer H) + proximity r M + proximity r U⁻¹ := by
    apply (compare_mean pc ((lc.mul cm).mul uc) _).trans
      ((proximity_mul_le (lc.mul cm) uc).trans (add_le_add_left (proximity_mul_le lc cm) _))
    intro w hw
    have ins := sphere_subset_closedBall hw
    have da := (base w ins).differentiableAt
    have dn : deriv H w = -((N:ℂ)*f w^(N-1)*deriv f w) := by
      change deriv ((fun _ ↦ (1:ℂ)) - f^N) w = _
      rw [deriv_sub (differentiableAt_const _) (da.pow N),deriv_const,zero_sub]
      exact congrArg Neg.neg (da.hasDerivAt.pow N).deriv
    have ew : (unitLogDer H * M * U⁻¹) w = (N:ℂ)*P w := by
      change deriv H w/H w * (f w/G w) * (deriv G w/G w)⁻¹ = (N:ℂ)*(f w^N/H w)
      rw [dn,dG w ins,show f w^N = f w^(N-1)*f w by rw [← pow_succ]; congr 1; omega]
      field_simp [nd w ins,nz w ins,ng w ins]
    rw [ew,norm_mul,Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast n)
  have u0 : ‖U 0‖ = ‖deriv f 0‖ := by
    change ‖deriv G 0/G 0‖ = _
    rw [dG 0 (mem_closedBall_self (abs_nonneg r))]
    simp [G,f0]
  have h4 : proximity r U⁻¹ ≤ proximity r U := by
    rw [proximity_inv_unit hu un,u0]
    linarith [Real.log_nonneg slope]
  have gm : proximity r G⁻¹ = proximity r G := by rw [proximity_inv_unit hg ng]; simp [G,f0]
  have h5 : proximity r M ≤ Real.log 2 + proximity r G⁻¹ := by
    apply (compare_mean cm (continuousOn_const.sub (gc.inv₀ hnG)) _).trans (proximity_one_sub (gc.inv₀ hnG))
    intro w hw
    have eqn : M w = -(1-(G w)⁻¹) := by
      change f w/(1-f w) = -(1-(1-f w)⁻¹)
      field_simp [show 1-f w ≠ 0 from hnG w hw]
      ring
    rw [eqn,norm_neg]
    rfl
  have h6 : proximity r G ≤ Real.log 2 + proximity r f := proximity_one_sub c
  change _ ≤ _ + _ + proximity r (unitLogDer H) + proximity r U
  linarith

/-- A uniform mean-growth bound on every circle for unramified disk maps
vanishing at the center with normalized derivative and omitting the N-th
roots of unity. The constant is independent of the map, the radius and N. -/
theorem punctured_disk_mean_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (ball 0 1) → f 0 = 0 → (∀ z ∈ ball 0 1, deriv f z ≠ 0) →
      1 ≤ ‖deriv f 0‖ → (∀ z ∈ ball 0 1, f z^N ≠ 1) →
      ∀ r : ℝ, 0 ≤ r → r < 1 → N*proximity r f ≤ C*(1+Real.log ((1-r)⁻¹)) := by
  let K := 10*Real.exp 2
  let A := 8*Real.log 2 + 4*Real.log K + 4*Real.log 8 + (1+Real.log 2)/2
  have kp : 1 ≤ K := by dsimp [K]; linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)]
  have kpos := zero_lt_one.trans_le kp
  have a0 : 0 ≤ A := by dsimp [A]; positivity [Real.log_nonneg kp]
  let C := 2*(A+8*Real.log 4+8*Real.log 2)+16
  have cp : 0 < C := by dsimp [C]; positivity
  refine ⟨C,cp,?_⟩
  intro N large f hol f0 et slope avoids r r0 r1
  let V := fun s ↦ (N:ℝ)*proximity s f
  have nn : (2:ℝ) ≤ N := by exact_mod_cast large
  have localBound (t : ℝ) (tn : 0 ≤ t) (ti : t < 1) :
      ∃ M : ℝ, ∀ s, 0 ≤ s → s ≤ t → V s ≤ M := by
    let G := fun z : ℂ ↦ logSize (f z)
    have cont : ContinuousOn G (closedBall 0 t) :=
      continuous_logSize.comp_continuousOn (hol.continuousOn.mono (closedBall_subset_ball ti))
    obtain ⟨w,_,maximal⟩ := (isCompact_closedBall (0:ℂ) t).exists_isMaxOn
      ⟨0,mem_closedBall_self tn⟩ cont
    refine ⟨N*G w,fun s sn st ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)⟩
    have inc : sphere (0:ℂ) |s| ⊆ closedBall 0 t := by
      rw [abs_of_nonneg sn]; exact sphere_subset_closedBall.trans (closedBall_subset_closedBall st)
    exact circleAverage_mono_on_of_le_circle (cont.mono inc).circleIntegrable' (fun z hz ↦ maximal (inc hz))
  have step (u R : ℝ) (un : 0 ≤ u) (gap : u < R) (R1 : R < 1) :
      V u ≤ V R/2 + A + 8*Real.log ((R-u)⁻¹) := by
    have inc := closedBall_subset_ball (x := (0:ℂ)) R1
    have incu := closedBall_subset_ball (x := (0:ℂ)) (gap.trans R1)
    have h := degree_mean_inequality N (by omega) f un (hol.mono incu) f0
      (fun z hz ↦ et z (incu hz)) slope (fun z hz ↦ avoids z (incu hz))
    let X := Real.log 2 + V R
    have vR : 0 ≤ V R := mul_nonneg (Nat.cast_nonneg _) (proximity_nonneg ..)
    have x0 : 0 ≤ X := by dsimp [X]; positivity
    have estimate (k : ℕ) (kpos : 0 < k) (kn : k ≤ N) (av : ∀ z ∈ closedBall 0 R, f z^k ≠ 1) :
        proximity u (unitLogDer (1-f^k)) ≤ Real.log (K*(1+X)/(R-u)^2) := by
      apply unitLogDer_mean un gap R1.le
      · exact fun z hz ↦ analyticAt_const.sub ((hol z (inc hz)).pow k)
      · exact fun z hz ↦ sub_ne_zero.mpr (av z hz).symm
      · simp [f0,kpos.ne']
      · have cover : sphere (0:ℂ) |R| ⊆ ball 0 1 := by
          rw [abs_of_pos (un.trans_lt gap)]; exact sphere_subset_closedBall.trans inc
        have upper := proximity_one_sub ((hol.continuousOn.mono cover).pow k)
        rw [proximity_pow] at upper
        exact upper.trans (add_le_add_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast kn : (k:ℝ) ≤ N) (proximity_nonneg ..)) _)
    have hN := estimate N (by omega) le_rfl (fun z hz ↦ avoids z (inc hz))
    have hOne := estimate 1 one_pos (by omega) (fun z hz ↦ by
      rw [pow_one]; intro e; exact avoids z (inc hz) (by rw [e,one_pow]))
    rw [pow_one] at hOne
    have big : V u ≤ 8*Real.log 2 + 4*Real.log (K*(1+X)/(R-u)^2) := by
      dsimp [V]
      nlinarith [mul_nonneg (sub_nonneg.mpr nn) (proximity_nonneg u f)]
    have xpos : 0 < 1+X := by positivity
    have shrink := Real.log_le_sub_one_of_pos (show 0 < (1+X)/8 by positivity)
    rw [Real.log_div xpos.ne' (by norm_num)] at shrink
    rw [Real.log_div (mul_pos kpos xpos).ne' (pow_ne_zero 2 (sub_ne_zero.mpr gap.ne')),
      Real.log_mul kpos.ne' xpos.ne',Real.log_pow] at big
    rw [Real.log_inv]
    dsimp only [A,X] at big shrink ⊢
    norm_num at big
    linarith only [big, shrink]
  have h := bootstrap_circle_growth V A 8 (by norm_num) localBound step r0 r1
  rw [Real.log_div (by norm_num) (sub_ne_zero.mpr r1.ne')] at h
  have l0 : 0 ≤ Real.log ((1-r)⁻¹) := Real.log_nonneg ((one_le_inv₀ (sub_pos.mpr r1)).mpr (by linarith))
  rw [Real.log_inv] at l0 ⊢
  change V r ≤ _
  dsimp [C]
  nlinarith [mul_nonneg a0 l0, mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)) l0,
    mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) l0]

end OggCES.CDT

