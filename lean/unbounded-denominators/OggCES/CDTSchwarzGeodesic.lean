module
public import OggCES.CDTSchwarzBankValues
/-! Boundary image of the remaining side of the Schwarz triangle. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open ProbabilityTheory Filter Set
open scoped Topology ComplexConjugate

private theorem parameters_edge {N : ℕ} (h : 2≤N) :
    0<lower N ∧ lower N<1/2 ∧ 0<upper N ∧ upper N<1 := by
  have nn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have ip := inv_lt_one_of_one_lt₀ nn
  have zp : 0<(N:ℝ)⁻¹ := by positivity
  unfold lower upper
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem edgeKernel_pos {a d : ℝ} (ha : 0<a) (sa : a<1) (hd : 0<d) (sd : d<1) :
    0<edgeKernel a d := by
  have s := edgeKernel_hasSum ha sa (by rwa [abs_of_pos hd] : |d|<1)
  have nn (n : ℕ) : 0≤(Ring.multichoose a n*Ring.multichoose (1-a) n)*d^n :=
    mul_nonneg (mul_nonneg (mrange ha sa n).1 (mrange (sub_pos.mpr sa) (by linarith) n).1) (pow_nonneg hd.le n)
  have b := s.summable.le_tsum 0 (fun j _ ↦ nn j)
  rw [s.tsum_eq] at b
  exact zero_lt_one.trans_le (by simpa using b)

theorem phase_rect (a : ℝ) :
    bankPhase a = (Real.cos (Real.pi*a):ℂ)-(Real.sin (Real.pi*a):ℂ)*Complex.I := by
  rw [bankPhase,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero),Complex.log_neg_one,
    show (Real.pi:ℂ)*Complex.I*↑(-a) = ((-(Real.pi*a):ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

private theorem phase_re {a : ℝ} (ha : 0<a) (sa : a<1/2) : 0<(bankPhase a).re := by
  rw [phase_rect]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
    mul_zero,zero_mul,sub_zero]
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩

private theorem phase_complement (a : ℝ) : bankPhase (1-a) = -conj (bankPhase a) := by
  rw [phase_rect,phase_rect,show Real.pi*(1-a)=Real.pi-Real.pi*a by ring,Real.cos_pi_sub,Real.sin_pi_sub]
  simp only [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

private theorem bscale (a : ℝ) : (beta a a)⁻¹ = gammaAmplitude a := by
  rw [beta,gammaAmplitude,show a+a=2*a by ring,inv_div,sq]

private theorem lead_scale {N : ℕ} (h : 2≤N) {d : ℝ} (hd : 0<d) :
    let C := fun a : ℝ ↦ beta a (1-a)/beta a a*d^a
    (d⁻¹)^((N:ℝ)⁻¹)*C (upper N) = scale N*C (lower N) := by
  dsimp only
  have hp := parameters_edge h
  have comp : 1-upper N=lower N := by unfold lower upper;ring
  have comp' : 1-lower N=upper N := by unfold lower upper;ring
  have bs (a b : ℝ) : beta a b=beta b a := by simp [beta,add_comm,mul_comm]
  rw [comp,comp',bs (upper N),div_eq_mul_inv,div_eq_mul_inv,bscale,bscale,←amplitude_ratio h,
    Real.inv_rpow hd.le,←Real.rpow_neg hd.le]
  have pw : d^(-(N:ℝ)⁻¹)*d^(upper N) = d^(lower N) := by
    rw [←Real.rpow_add hd];congr 1;unfold lower upper;ring
  rw [←pw]
  field_simp [(amplitude_pos hp.1).ne']

/-- The parametrization of the lower bank as one Möbius transform of two
positive real periods. -/
def thirdEdge (N : ℕ) (d : ℝ) : ℂ :=
  let A : ℂ := edgeKernel (lower N) d
  let B : ℂ := edgeKernel (lower N) (1-d)
  (A+bankPhase (upper N)*B)/(A+bankPhase (lower N)*B)

private theorem denominator_pos {N : ℕ} (h : 2≤N) {d : ℝ} (hd : 0<d) (sd : d<1) :
    0<((edgeKernel (lower N) d:ℂ)+bankPhase (lower N)*(edgeKernel (lower N) (1-d):ℂ)).re := by
  have hp := parameters_edge h
  have sl : lower N<1 := by linarith [hp.2.1]
  rw [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact add_pos (edgeKernel_pos hp.1 sl hd sd) (mul_pos (phase_re hp.1 hp.2.1)
    (edgeKernel_pos hp.1 sl (sub_pos.mpr sd) (by linarith)))

/-- Actual boundary limit of the developing map on the third side. -/
theorem cutSchwarz_third_edge {N : ℕ} (h : 2≤N) {d : ℝ} (hd : 0<d) (sd : d<1) :
    Tendsto (fun y : ℝ ↦ cutSchwarz N ((((d⁻¹:ℝ):ℂ)-y*Complex.I)^((N:ℂ)⁻¹))) (𝓝[>] 0)
      (𝓝 (thirdEdge N d)) := by
  have hp := parameters_edge h
  have ls : lower N<1 := by linarith [hp.2.1]
  have hn : N≠0 := by omega
  let C := fun a : ℝ ↦ beta a (1-a)/beta a a*d^a
  have pos : 0<C (lower N) := mul_pos (div_pos (beta_pos hp.1 (sub_pos.mpr ls)) (beta_pos hp.1 hp.1)) (Real.rpow_pos_of_pos hd _)
  let A : ℂ := edgeKernel (lower N) d
  let B : ℂ := edgeKernel (lower N) (1-d)
  have comp (t : ℝ) (ht : |t|<1) : edgeKernel (upper N) t = edgeKernel (lower N) t :=
    (show upper N=1-lower N by unfold upper lower;ring) ▸ edgeKernel_complement hp.1 ls ht
  have lu := cutGauss_lower_bank hp.2.2.1 hp.2.2.2 hd sd
  rw [comp d (by rwa [abs_of_pos hd]),comp (1-d) (by rw [abs_of_pos (sub_pos.mpr sd)];linarith)] at lu
  have ld := cutGauss_lower_bank hp.1 ls hd sd
  have nz : A+bankPhase (lower N)*B≠0 := by
    intro e
    have k : 0<(A+bankPhase (lower N)*B).re := denominator_pos h hd sd
    rw [e,Complex.zero_re] at k
    exact (lt_irrefl 0) k
  have rt : Tendsto (fun y : ℝ ↦ (((d⁻¹:ℝ):ℂ)-y*Complex.I)^((N:ℂ)⁻¹)) (𝓝[>] 0)
      (𝓝 (((d⁻¹)^((N:ℝ)⁻¹):ℝ):ℂ)) := by
    have base : Tendsto (fun y : ℝ ↦ ((d⁻¹:ℝ):ℂ)-y*Complex.I) (𝓝[>] 0) (𝓝 ((d⁻¹:ℝ):ℂ)) := by
      simpa using ((show Continuous (fun y : ℝ ↦ ((d⁻¹:ℝ):ℂ)-y*Complex.I) by fun_prop).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    rw [Complex.ofReal_cpow (inv_nonneg.mpr hd.le),Complex.ofReal_inv (↑N:ℝ),Complex.ofReal_natCast]
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr (inv_pos.mpr hd))).tendsto.comp base
  change Tendsto _ _ (𝓝 ((C (upper N):ℂ)*(A+bankPhase (upper N)*B))) at lu
  change Tendsto _ _ (𝓝 ((C (lower N):ℂ)*(A+bankPhase (lower N)*B))) at ld
  have lim := ((tendsto_const_nhds (x:=(scale N:ℂ)⁻¹)).mul rt).mul (lu.div ld (mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') nz))
  have cn := congrArg Complex.ofReal (lead_scale h hd)
  change (((d⁻¹)^((N:ℝ)⁻¹)*C (upper N):ℝ):ℂ) = ((scale N*C (lower N):ℝ):ℂ) at cn
  simp only [Complex.ofReal_mul] at cn
  have cv : ((scale N:ℂ)⁻¹*↑((d⁻¹)^((N:ℝ)⁻¹)))*((C (upper N):ℂ)*(A+bankPhase (upper N)*B)/((C (lower N):ℂ)*(A+bankPhase (lower N)*B))) = thirdEdge N d := by
    change _ = (A+bankPhase (upper N)*B)/(A+bankPhase (lower N)*B)
    rw [mul_div_mul_comm]
    calc
      _ = ((scale N:ℂ)⁻¹*(↑((d⁻¹)^((N:ℝ)⁻¹))*(C (upper N):ℂ))/(C (lower N):ℂ))*
          ((A+bankPhase (upper N)*B)/(A+bankPhase (lower N)*B)) := by ring
      _ = _ := by rw [cn,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (scale_pos h).ne'),div_self (Complex.ofReal_ne_zero.mpr pos.ne'),one_mul]
  rw [cv] at lim
  apply lim.congr
  intro y
  simp only [cutSchwarz,Complex.cpow_nat_inv_pow _ hn,Pi.div_apply]

/-- In the Cayley half-plane, the remaining side is a horizontal
hyperbolic geodesic. Its imaginary part is independent of the point d. -/
theorem thirdEdge_cayley {N : ℕ} (h : 2≤N) {d : ℝ} (hd : 0<d) (sd : d<1) :
    let q := bankPhase (lower N)
    (1+thirdEdge N d)/(1-thirdEdge N d) =
      ((edgeKernel (lower N) d / edgeKernel (lower N) (1-d):ℝ):ℂ)/(q.re:ℂ) +
        ((q.im/q.re:ℝ):ℂ)*Complex.I := by
  let a := lower N
  let q := bankPhase a
  let A := edgeKernel a d
  let B := edgeKernel a (1-d)
  have hp := parameters_edge h
  have sl : a<1 := by dsimp [a];linarith [hp.2.1]
  have pb : 0<B := edgeKernel_pos hp.1 sl (sub_pos.mpr sd) (by linarith)
  have pr : 0<q.re := phase_re hp.1 hp.2.1
  have nl : 0<((A:ℂ)+q*(B:ℂ)).re := denominator_pos h hd sd
  have nd : (A:ℂ)+q*(B:ℂ) ≠ 0 := by intro eqn;rw [eqn,Complex.zero_re] at nl;exact (lt_irrefl 0) nl
  have eqn : bankPhase (upper N) = -conj q := by
    rw [show upper N=1-a by dsimp [lower,upper,a];ring,phase_complement]
  change (1+((A:ℂ)+bankPhase (upper N)*(B:ℂ))/((A:ℂ)+q*(B:ℂ)))/
      (1-((A:ℂ)+bankPhase (upper N)*(B:ℂ))/((A:ℂ)+q*(B:ℂ))) = _
  rw [eqn,one_add_div nd,one_sub_div nd,div_div_div_cancel_right₀ nd]
  have df : ((A:ℂ)+q*(B:ℂ))-((A:ℂ)+(-conj q)*(B:ℂ))=2*(q.re:ℂ)*(B:ℂ) := by
    have c := Complex.add_conj q
    push_cast at c
    linear_combination (B:ℂ)*c
  have sm : ((A:ℂ)+q*(B:ℂ))+((A:ℂ)+(-conj q)*(B:ℂ)) =
      2*(A:ℂ)+2*(q.im:ℂ)*Complex.I*(B:ℂ) := by
    have c : q-conj q=2*(q.im:ℂ)*Complex.I := by apply Complex.ext <;> simp; ring
    linear_combination (B:ℂ)*c
  rw [df,sm]
  change _ = ((A/B:ℝ):ℂ)/(q.re:ℂ)+((q.im/q.re:ℝ):ℂ)*Complex.I
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr pb.ne',Complex.ofReal_ne_zero.mpr pr.ne']

/-- Every point on this boundary arc lies strictly inside the unit disk. -/
theorem thirdEdge_norm_lt_one {N : ℕ} (h : 2≤N) {d : ℝ} (hd : 0<d) (sd : d<1) :
    ‖thirdEdge N d‖<1 := by
  let a := lower N
  let q := bankPhase a
  let A := edgeKernel a d
  let B := edgeKernel a (1-d)
  have hp := parameters_edge h
  have sl : a<1 := by dsimp [a];linarith [hp.2.1]
  have pa : 0<A := edgeKernel_pos hp.1 sl hd sd
  have pb : 0<B := edgeKernel_pos hp.1 sl (sub_pos.mpr sd) (by linarith)
  have pr : 0<q.re := phase_re hp.1 hp.2.1
  have nl : 0<((A:ℂ)+q*(B:ℂ)).re := denominator_pos h hd sd
  have nd : (A:ℂ)+q*(B:ℂ) ≠ 0 := by intro eqn;rw [eqn,Complex.zero_re] at nl;exact (lt_irrefl 0) nl
  change ‖((A:ℂ)+bankPhase (upper N)*(B:ℂ))/((A:ℂ)+q*(B:ℂ))‖<1
  rw [norm_div,div_lt_one (norm_pos_iff.mpr nd),show upper N=1-a by dsimp [lower,upper,a];ring,phase_complement]
  change ‖(A:ℂ)+(-conj q)*(B:ℂ)‖<‖(A:ℂ)+q*(B:ℂ)‖
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.neg_re,
    Complex.conj_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.add_im,Complex.mul_im,Complex.neg_im,Complex.conj_im,neg_neg,
    zero_add]
  nlinarith [mul_pos (mul_pos pa pr) pb]

end OggCES.CDT.Schwarz
