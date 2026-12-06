module

public import OggCES.JFiniteExtension
public import OggCES.FiniteLevelReciprocity
public import OggCES.AnalyticModularPolynomial
public import OggCES.LaurentEvaluation
public import OggCES.TranslatedClearingForm

/-! Fourier expansions and coefficient reciprocity for the actual modular
equation branches j(Nγz) in the principal-level parameter q_N. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.OrbitReciprocity

open PowerSeries Function UpperHalfPlane LaurentEvaluation
open scoped MatrixGroups Polynomial

/-- The integral j unit evaluated at u Xᵉ, divided by u Xᵉ. -/
def branch {K : Type*} [Field K] (e : ℕ) (he : e ≠ 0) (u : K) : LaurentSeries K :=
  HahnSeries.single (-(e:ℤ)) u⁻¹ * HahnSeries.ofPowerSeries ℤ K
    (expand e he (rescale u (map (Int.castRingHom K) JFourier.unitSeries)))

theorem branch_coeff {K : Type*} [Field K] (e : ℕ) (he : e ≠ 0) (u : K) (i : ℤ) :
    (branch e he u).coeff i =
      if i+e < 0 then 0 else if e ∣ (i+e).natAbs then
        u⁻¹ * (u^((i+e).natAbs/e) * (JFourier.unitSeries.coeff ((i+e).natAbs/e) : K)) else 0 := by
  rw [branch,HahnSeries.coeff_single_mul,sub_neg_eq_add]
  change u⁻¹ * ((_ : PowerSeries K) : LaurentSeries K).coeff (i+e) = _
  rw [PowerSeries.coeff_coe]
  split_ifs with h d
  · rw [mul_zero]
  · simp [coeff_expand,d]
  · simp [coeff_expand,d]

theorem act_branch {K : Type*} [Field K] [CharZero K] (s : K ≃+* K) (e : ℕ) (he : e ≠ 0) (u : K) :
    FourierGalois.act K s (branch e he u) = branch e he (s u) := by
  ext i
  change s ((branch e he u).coeff i) = _
  simp only [branch_coeff]
  split_ifs <;> simp

private theorem phase_zpow (k : ℕ) (t : ℤ) :
    Periodic.qParam 1 ((t:ℂ)/k) = RationalTranslation.phase k ^ t := by
  simp only [Periodic.qParam,RationalTranslation.phase,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast,
    div_one,← Complex.exp_intCast_mul]
  congr 1
  ring

theorem phase_at_split {N : ℕ} {g : SL(2,ℤ)} (s : CuspSplit N g) (hn : 0 < N) (z : ℍ) :
    Periodic.qParam 1 (s.arg z) = RationalTranslation.phase s.k ^ s.t * Periodic.qParam N z ^ (s.a^2) := by
  have period : (N:ℤ) ∣ (N:ℤ)*(g 1 0)^2 := dvd_mul_right _ _
  have expn : dilatedCuspOrder N N g = s.a^2 := by
    apply Nat.eq_of_mul_eq_mul_right s.kpos
    rw [s.exponent_mul period]
    calc N * s.a = (s.a*s.k)*s.a := congrArg (· * s.a) s.ak.symm
         _ = _ := by ring
  rw [s.q_arg period hn,phase_zpow,expn]

private theorem eval_branch (e : ℕ) (he : e ≠ 0) (u q f : ℂ) (uq : u ≠ 0) (nq : q ≠ 0)
    (hs : HasSum (fun n : ℕ ↦ (JFourier.unitSeries.coeff n : ℂ) * (u*q^e)^n/(u*q^e)) f) :
    Evaluates (branch e he u) q f := by
  let j (n : ℕ) := (e:ℤ)*n-e
  have inj : Injective j := by
    intro a b h
    change (e:ℤ)*a-e = e*b-e at h
    exact_mod_cast mul_left_cancel₀ (Int.natCast_ne_zero.mpr he) (sub_left_inj.mp h)
  apply (inj.hasSum_iff (fun i hi ↦ ?_)).mp
  · apply hs.congr_fun
    intro n
    have eqn : (j n+e).natAbs = e*n := by simp only [j,sub_add_cancel,Int.natAbs_mul,Int.natAbs_natCast]
    have pos : 0 ≤ j n + e := by dsimp [j]; rw [sub_add_cancel]; positivity
    change (branch e he u).coeff (j n) * q^(j n) = _
    rw [branch_coeff,ite_eq_right pos.not_gt,eqn,ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he)]
    simp only [j,zpow_sub₀ nq,zpow_mul,zpow_natCast,mul_pow]
    field_simp
  · have zero : (branch e he u).coeff i = 0 := by
      rw [branch_coeff]
      split_ifs with h d
      · rfl
      · exfalso
        obtain ⟨v,hv⟩ := d
        apply hi
        refine ⟨v,?_⟩
        have int := Int.natAbs_of_nonneg (show 0 ≤ i + e by omega)
        rw [hv] at int
        dsimp [j]
        push_cast at int
        omega
      · rfl
    simp [zero]

/-- At width N, the formal Laurent series with phase ζ_k^t really sums
to the modular function j(Nγz) at every z in the upper half-plane. -/
theorem evaluates_split {N : ℕ} (hn : 0 < N) {g : SL(2,ℤ)} (s : CuspSplit N g) (z : ℍ) :
    Evaluates (branch (s.a^2) (pow_ne_zero _ s.apos.ne') (RationalTranslation.phase s.k ^ s.t))
      (Periodic.qParam N z) (analyticJ (dilatePoint N hn (g • z))) := by
  have ext : dilatePoint N hn (g • z) = s.h • s.arg z := UpperHalfPlane.ext (s.mobius z).1.symm
  rw [ext,analyticJ_invariant]
  apply eval_branch _ _ _ _ _ (zpow_ne_zero _ ((RationalTranslation.phase_primitive s.kpos).ne_zero s.kpos.ne'))
    (Periodic.qParam_ne_zero _)
  have one : dilatePoint 1 one_pos (s.arg z) = s.arg z := by ext; simp [dilatePoint]
  simpa only [pow_one,one,phase_at_split s hn z] using JFourier.hasSum_dilated 1 one_pos (s.arg z)

/-- An actual coefficient automorphism sends ζ_k^t to ζ_k^(χ_k(σ)t). -/
theorem cyclotomic_branch {N : ℕ} {g : SL(2,ℤ)} (s : CuspSplit N g) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let _ : NeZero s.k := ⟨s.kpos.ne'⟩
    let hζ := RationalTranslation.phase_primitive s.kpos
    let d := ((hζ.autToPow ℚ σ : ZMod s.k).val : ℤ)
    FourierGalois.act ℂ σ.toRingEquiv (branch (s.a^2) (pow_ne_zero _ s.apos.ne') (RationalTranslation.phase s.k ^ s.t)) =
      branch (s.a^2) (pow_ne_zero _ s.apos.ne') (RationalTranslation.phase s.k ^ (d*s.t)) := by
  let _ : NeZero s.k := ⟨s.kpos.ne'⟩
  let hζ := RationalTranslation.phase_primitive s.kpos
  dsimp only
  rw [act_branch,map_zpow₀,zpow_mul,zpow_natCast]
  exact congrArg (fun v : ℂ ↦ branch (s.a^2) _ (v ^ s.t)) (hζ.autToPow_spec ℚ σ).symm

/-- Reindex the actual integral matrix branches by a unit modulo k.
The lift of the unit is chosen coprime to a top-row entry so the new
matrix is still primitive at every prime. -/
theorem reindex_split {N : ℕ} (hn : 0 < N) {g : SL(2,ℤ)} (s : CuspSplit N g)
    (u : (ZMod s.k)ˣ) :
    ∃ (g' : SL(2,ℤ)) (r : CuspSplit N g') (D : ℕ), r.a = s.a ∧ r.k = s.k ∧
      r.t = D * s.t ∧ (D : ZMod s.k) = u := by
  let _ : NeZero s.k := ⟨s.kpos.ne'⟩
  have aux : ∃ l : ℤ, s.h 0 0 + (N:ℤ)*l ≠ 0 ∧
      IsCoprime (s.h 0 0 + (N:ℤ)*l) (s.h 0 1) := by
    by_cases h : s.h 0 0 = 0
    · have b : s.h 0 1 ≠ 0 := by
        intro z
        obtain ⟨p,q,eq⟩ := s.h.isCoprime_row 0
        simp [h,z] at eq
      exact ⟨s.h 0 1,by simpa [h] using mul_ne_zero (Int.natCast_ne_zero.mpr hn.ne') b,
        by simpa [mul_comm] using (s.h.isCoprime_row 0).add_mul_left_left (N:ℤ)⟩
    · exact ⟨0,by simpa using h,by simpa using s.h.isCoprime_row 0⟩
  obtain ⟨l,nA,cAB⟩ := aux
  let A := s.h 0 0 + (N:ℤ)*l
  let M := s.k*A.natAbs
  let _ : NeZero M := ⟨mul_ne_zero s.kpos.ne' (Int.natAbs_pos.mpr nA).ne'⟩
  have dk : s.k ∣ M := dvd_mul_right _ _
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective dk u
  let D := v.val.val
  have hd : (D : ZMod s.k) = u := by
    calc (D : ZMod s.k) = ZMod.castHom dk (ZMod s.k) (D : ZMod M) := (map_natCast ..).symm
         _ = _ := by rw [show (D : ZMod M) = v.val from ZMod.natCast_zmod_val _]; exact congrArg Units.val hv
  have cAD : IsCoprime A (D:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change A.natAbs.gcd (D:ℤ).natAbs = 1
    rw [Int.natAbs_natCast,Nat.gcd_comm]
    exact Nat.Coprime.of_dvd_right (dvd_mul_left ..) (ZMod.val_coe_unit_coprime v)
  obtain ⟨H,hA,hB⟩ := (cAD.mul_right cAB).exists_SL2_row 0
  let U := g 0 0+l*s.a
  let V := (D:ℤ)*(g 0 1+l*s.t)
  let W := H 1 0*(s.a:ℤ)
  let Z := H 1 0*((D:ℤ)*s.t)+H 1 1*(s.k:ℤ)
  have nx : (N:ℤ)*U = H 0 0*(s.a:ℤ) := by
    rw [hA]; dsimp [U,A]; linear_combination s.x0
  have ny : (N:ℤ)*V = H 0 0*((D:ℤ)*s.t)+H 0 1*(s.k:ℤ) := by
    rw [hA,hB]; dsimp [V,A]; linear_combination (D:ℤ)*s.x1
  have dH := H.property
  rw [Matrix.det_fin_two] at dH
  have prod : (s.a:ℤ)*(s.k:ℤ) = (N:ℤ) := by exact_mod_cast s.ak
  have det : U*Z - V*W = 1 := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne')
    calc
      (N:ℤ)*(U*Z-V*W) = ((N:ℤ)*U)*Z-((N:ℤ)*V)*W := by ring
      _ = (H 0 0*H 1 1-H 0 1*H 1 0)*((s.a:ℤ)*s.k) := by rw [nx,ny]; dsimp [W,Z]; ring
      _ = _ := by rw [dH,prod]; ring
  let G : SL(2,ℤ) := ⟨!![U,V;W,Z],by simpa [Matrix.det_fin_two_of] using det⟩
  have aeq : s.a = Int.gcd ((N:ℤ)*U) W := by
    rw [nx,show W = H 1 0*(s.a:ℤ) from rfl,Int.gcd_mul_right,
      Int.isCoprime_iff_gcd_eq_one.mp (H.isCoprime_col 0),Int.natAbs_natCast,one_mul]
  let r : CuspSplit N G := ⟨s.a,s.k,(D:ℤ)*s.t,H,s.apos,s.kpos,aeq,s.ak,nx,rfl,ny,rfl⟩
  exact ⟨G,r,D,rfl,rfl,rfl,hd⟩

/-- All Laurent representatives of actual modular equation branches at Γ(N). -/
def branches (N : ℕ) : Set (LaurentSeries ℂ) :=
  {x | ∃ (g : SL(2,ℤ)) (s : CuspSplit N g),
    x = branch (s.a^2) (pow_ne_zero _ s.apos.ne') (RationalTranslation.phase s.k ^ s.t)}

/-- Every coefficient conjugate is again the expansion of an actual branch. -/
theorem act_mem_branches {N : ℕ} (hn : 0 < N) (σ : ℂ ≃ₐ[ℚ] ℂ)
    {x : LaurentSeries ℂ} (hx : x ∈ branches N) :
    FourierGalois.act ℂ σ.toRingEquiv x ∈ branches N := by
  obtain ⟨g,s,rfl⟩ := hx
  let _ : NeZero s.k := ⟨s.kpos.ne'⟩
  let hζ := RationalTranslation.phase_primitive s.kpos
  let u := hζ.autToPow ℚ σ
  obtain ⟨g',r,D,ha,hk,ht,hD⟩ := reindex_split hn s u
  refine ⟨g',r,?_⟩
  have phase : RationalTranslation.phase s.k ^ D = RationalTranslation.phase s.k ^ u.val.val := by
    apply pow_eq_pow_of_modEq _ hζ.pow_eq_one
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rwa [ZMod.natCast_zmod_val]
  rw [cyclotomic_branch,ht,hk]
  simp only [zpow_mul,zpow_natCast,phase,ha,u]

/-- The subfield generated over ℚ by the actual branches. -/
def orbitField (N : ℕ) : Subfield (LaurentSeries ℂ) := Subfield.closure (branches N)

/-- The field generated by j(Nγz), γ ∈ SL₂(ℤ), is stable under all
coefficient automorphisms over ℚ. -/
theorem orbitField_stable {N : ℕ} (hn : 0 < N) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (orbitField N).map (FourierGalois.act ℂ σ.toRingEquiv) = orbitField N := by
  rw [orbitField,RingHom.map_field_closure]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact act_mem_branches hn σ hx
  · intro x hx
    refine ⟨_,act_mem_branches hn σ.symm hx,?_⟩
    ext i
    exact σ.apply_symm_apply _

open Filter
open scoped Topology

/-- A Laurent series at width N is determined by its analytic values on ℍ. -/
theorem eq_of_evaluates {N : ℕ} (hn : 0 < N) {X Y : LaurentSeries ℂ} {f : ℍ → ℂ}
    (hX : ∀ z : ℍ, Evaluates X (Periodic.qParam N z) (f z))
    (hY : ∀ z : ℍ, Evaluates Y (Periodic.qParam N z) (f z)) : X = Y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_zero_germ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hs
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have pos := Periodic.im_invQParam_pos_of_norm_lt_one hN (mem_ball_zero_iff.mp hs) hq
  let z := ofComplex (Periodic.invQParam N q)
  have eq : Periodic.qParam N z = q := by
    simpa only [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv hN.ne' hq
  simpa only [eq,sub_self] using (hX z).sub (hY z)

/-- The unique actual width-N expansion indexed by a Γ₀(N) coset. -/
def expansion {N : ℕ} (hn : 0 < N) (c : GammaZeroCosets N) : LaurentSeries ℂ :=
  let s := (split_nonempty N hn c.out⁻¹).some
  branch (s.a^2) (pow_ne_zero _ s.apos.ne') (RationalTranslation.phase s.k ^ s.t)

theorem evaluates_expansion {N : ℕ} (hn : 0 < N) (c : GammaZeroCosets N) (z : ℍ) :
    Evaluates (expansion hn c) (Periodic.qParam N z) (analyticJBranch hn c z) :=
  evaluates_split hn (split_nonempty N hn c.out⁻¹).some z

theorem expansion_injective {N : ℕ} (hn : 0 < N) : Injective (expansion hn) := by
  intro a b he
  apply analyticJBranch_injective hn
  funext z
  exact HasSum.unique (he ▸ evaluates_expansion hn a z) (evaluates_expansion hn b z)

theorem range_expansion {N : ℕ} (hn : 0 < N) : Set.range (expansion hn) = branches N := by
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c.out⁻¹,(split_nonempty N hn c.out⁻¹).some,rfl⟩
  · rintro ⟨g,s,rfl⟩
    refine ⟨QuotientGroup.mk g⁻¹,eq_of_evaluates hn (evaluates_expansion hn _) (fun z ↦ ?_)⟩
    simpa only [analyticJBranch_mk,inv_inv] using evaluates_split hn s z

/-- Each conjugate corresponds to exactly one Γ₀(N) coset, and hence to
exactly one analytic branch in the modular equation. -/
theorem conjugate_expansion {N : ℕ} (hn : 0 < N) (σ : ℂ ≃ₐ[ℚ] ℂ) (c : GammaZeroCosets N) :
    ∃! c' : GammaZeroCosets N, expansion hn c' = FourierGalois.act ℂ σ.toRingEquiv (expansion hn c) := by
  have mem := act_mem_branches hn σ ((range_expansion hn) ▸ Set.mem_range_self c)
  rw [← range_expansion hn] at mem
  obtain ⟨b,hb⟩ := mem
  exact ⟨b,hb,fun y hy ↦ expansion_injective hn (hy.trans hb.symm)⟩

def conjugate {N : ℕ} (hn : 0 < N) (σ : ℂ ≃ₐ[ℚ] ℂ) (c : GammaZeroCosets N) :=
  (conjugate_expansion hn σ c).exists.choose

private theorem expansion_conjugate {N : ℕ} (hn : 0 < N) (σ : ℂ ≃ₐ[ℚ] ℂ) (c : GammaZeroCosets N) :
    expansion hn (conjugate hn σ c) = FourierGalois.act ℂ σ.toRingEquiv (expansion hn c) :=
  (conjugate_expansion hn σ c).exists.choose_spec

/-- The permutation representation on the actual Γ₀(N) cosets. -/
def permutation {N : ℕ} (hn : 0 < N) : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (GammaZeroCosets N) where
  toFun σ := {
    toFun := conjugate hn σ
    invFun := conjugate hn σ.symm
    left_inv c := by
      apply expansion_injective hn
      rw [expansion_conjugate,expansion_conjugate]
      ext i
      exact σ.symm_apply_apply _
    right_inv c := by
      apply expansion_injective hn
      rw [expansion_conjugate,expansion_conjugate]
      ext i
      exact σ.apply_symm_apply _ }
  map_one' := by
    ext c
    apply expansion_injective hn
    exact expansion_conjugate hn 1 c
  map_mul' σ τ := by
    ext c
    apply expansion_injective hn
    change expansion hn (conjugate hn (σ*τ) c) = expansion hn (conjugate hn σ (conjugate hn τ c))
    rw [expansion_conjugate,expansion_conjugate,expansion_conjugate]
    rfl

theorem expansion_permutation {N : ℕ} (hn : 0 < N) (σ : ℂ ≃ₐ[ℚ] ℂ) (c : GammaZeroCosets N) :
    expansion hn (permutation hn σ c) = FourierGalois.act ℂ σ.toRingEquiv (expansion hn c) :=
  expansion_conjugate hn σ c

open Polynomial
open scoped BigOperators

local instance (N : ℕ) [NeZero N] : Fintype (GammaZeroCosets N) :=
  Subgroup.fintypeQuotientOfFiniteIndex

/-- The actual orbit product in the width-N Laurent field. -/
def orbitPolynomial (N : ℕ) [NeZero N] : (LaurentSeries ℂ)[X] :=
  ∏ c : GammaZeroCosets N, (Polynomial.X - Polynomial.C (expansion (NeZero.pos N) c))

theorem orbitPolynomial_fixed (N : ℕ) [NeZero N] (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (orbitPolynomial N).map (FourierGalois.act ℂ σ.toRingEquiv) = orbitPolynomial N := by
  simp only [orbitPolynomial, Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,← expansion_permutation]
  exact Equiv.prod_comp (permutation (NeZero.pos N) σ) (fun c ↦ (Polynomial.X - Polynomial.C (expansion (NeZero.pos N) c) : (LaurentSeries ℂ)[X]))

private abbrev ratSeries (x : LaurentSeries ℂ) : ℚ[X] →+* LaurentSeries ℂ :=
  eval₂RingHom (HahnSeries.C.comp (Rat.castHom ℂ)) x

private theorem evaluates_rat {X Y : LaurentSeries ℂ} {q x y : ℂ} (nq : q ≠ 0)
    (hx : Evaluates X q x) (hy : Evaluates Y q y) (P : ℚ[X][X]) :
    Evaluates ((P.map (ratSeries X)).eval Y) q ((P.map (eval₂RingHom (Rat.castHom ℂ) x)).eval y) := by
  have inner (p : ℚ[X]) : Evaluates (ratSeries X p) q (p.eval₂ (Rat.castHom ℂ) x) := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simpa only [map_add,eval₂_add] using hp.add hr
    | monomial i c =>
      simpa only [ratSeries,coe_eval₂RingHom,eval₂_monomial,RingHom.comp_apply] using
        (eval_C ((Rat.castHom ℂ) c) q).mul nq (hx.pow nq i)
  induction P using Polynomial.induction_on' with
  | add p r hp hr => simpa only [Polynomial.map_add,eval_add] using hp.add hr
  | monomial i p =>
    simpa only [map_monomial,eval_monomial,coe_eval₂RingHom] using (inner p).mul nq (hy.pow nq i)

private theorem relation_degree (N : ℕ) [NeZero N] :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Q.natDegree = Fintype.card (GammaZeroCosets N) ∧
      ∀ z : ℍ, (Q.map (eval₂RingHom (Rat.castHom ℂ) (analyticJ z))).eval
        (analyticJ (dilatePoint N (NeZero.pos N) z)) = 0 := by
  classical
  let hn := NeZero.pos N
  obtain ⟨P,hm,hP⟩ := exists_analyticModularPolynomial N
  have van : ∀ z : ℍ, evaluateOnGammaZero hn P z = 0 := by
    intro z
    change Polynomial.eval (analyticJ (dilatePoint N hn z)) _ = 0
    rw [hP, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2,ℤ)) : GammaZeroCosets N))
    simp [analyticJBranch_mk]
  have ce := LaurentEvaluation.eval₂vars_eq_zero hn P van
  have eqn : LaurentDescent.eval₂vars (LaurentDescent.complexify JFourier.jSeries)
      (LaurentDescent.complexify (JFourier.jSeriesN N hn.ne')) P = 0 := by
    simpa only [JFourier.jSeries,JFourier.jSeriesN,JFourier.complexify_asLaurent] using ce
  obtain ⟨Q,hQ,hdeg,rel⟩ := JFourier.monic_relation_descent _ _ P hm eqn
  refine ⟨Q,hQ,?_,?_⟩
  · rw [hdeg,← hm.natDegree_map (evalRingHom (analyticJ UpperHalfPlane.I)),hP,
      natDegree_prod_of_monic (h := fun _ _ ↦ monic_X_sub_C _)]
    simp
  · intro z
    have h := congrArg LaurentDescent.complexify rel
    rw [map_zero] at h
    change LaurentDescent.complexify (Q.eval₂ (eval₂RingHom HahnSeries.C _) _) = 0 at h
    rw [hom_eval₂] at h
    let x := JFourier.asLaurent ℂ IntegralFourier.j
    let y := JFourier.asLaurent ℂ (IntegralFourier.substitute N hn.ne' IntegralFourier.j)
    have hi : LaurentDescent.complexify.comp (eval₂RingHom HahnSeries.C JFourier.jSeries) = ratSeries x := by
      ext <;> simp [ratSeries,x,JFourier.jSeries,JFourier.complexify_asLaurent]
    rw [hi,JFourier.complexify_asLaurent] at h
    have zx := JFourier.hasSum_laurentSeries 1 one_pos z
    have one : dilatePoint 1 one_pos z = z := by ext; simp [dilatePoint]
    rw [one,IntegralFourier.substitute_one] at zx
    have e := evaluates_rat (Periodic.qParam_ne_zero _) zx (JFourier.hasSum_laurentSeries N hn z) Q
    have hz : (Q.map (ratSeries x)).eval y = 0 := by rwa [eval_map]
    rw [show (Q.map (ratSeries _)).eval _ = 0 from hz] at e
    exact HasSum.unique e (by simp)

/-- The actual complete Laurent orbit product is the specialization of a
monic bivariate polynomial over ℚ at j(z) in the width-N parameter. -/
theorem rational_orbit_polynomial (N : ℕ) [NeZero N] :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Q.natDegree = Fintype.card (GammaZeroCosets N) ∧
      Q.map (eval₂RingHom (HahnSeries.C.comp (Rat.castHom ℂ))
        (JFourier.asLaurent ℂ (IntegralFourier.substitute N (NeZero.ne N) IntegralFourier.j))) =
        orbitPolynomial N := by
  classical
  let hn := NeZero.pos N
  let jN := JFourier.asLaurent ℂ (IntegralFourier.substitute N hn.ne' IntegralFourier.j)
  have hj (z : ℍ) : Evaluates jN (Periodic.qParam N z) (analyticJ z) := by
    have nN : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    let v : ℍ := ⟨(z:ℂ)/(N:ℂ),by rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]; exact div_pos z.im_pos (by exact_mod_cast hn)⟩
    have ez : dilatePoint N hn v = z := by ext; change (N:ℂ)*((z:ℂ)/N) = z; field_simp
    have eq : Periodic.qParam 1 v = Periodic.qParam N z := by
      simp only [Periodic.qParam,v,Complex.ofReal_one,Complex.ofReal_natCast,div_one]; ring_nf
    simpa only [eq,ez,Evaluates,jN] using JFourier.hasSum_laurentSeries N hn v
  obtain ⟨Q,hQ,hdeg,hroot⟩ := relation_degree N
  refine ⟨Q,hQ,hdeg,?_⟩
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)) (hQ.map _)
  · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (expansion_injective hn))
    intro c
    apply dvd_iff_isRoot.mpr
    apply eq_of_evaluates hn (f := fun _ ↦ 0) _ (fun z ↦ by simp [Evaluates])
    intro z
    have e := evaluates_rat (Periodic.qParam_ne_zero _) (hj z) (evaluates_expansion hn c z) Q
    simpa only [analyticJBranch,← analyticJ_invariant c.out⁻¹ z,hroot] using e
  · rw [hQ.natDegree_map,hdeg,natDegree_prod_of_monic (h := fun _ _ ↦ monic_X_sub_C _)]
    simp

/-- All scalar Fourier coefficients of all coefficients of the complete
orbit polynomial are rational. -/
theorem rational_orbit_coefficients (N : ℕ) [NeZero N] :
    ∃ A : (LaurentSeries ℚ)[X], A.map LaurentDescent.complexify = orbitPolynomial N := by
  obtain ⟨Q,_,_,hQ⟩ := rational_orbit_polynomial N
  let jN := JFourier.jSeriesN N (NeZero.ne N)
  refine ⟨Q.map (eval₂RingHom HahnSeries.C jN),?_⟩
  rw [Polynomial.map_map,← hQ]
  congr 1
  ext <;> simp [jN,JFourier.jSeriesN,JFourier.complexify_asLaurent]

theorem orbit_coefficient_rat (N : ℕ) [NeZero N] (i : ℕ) (m : ℤ) :
    ∃ a : ℚ, ((orbitPolynomial N).coeff i).coeff m = (a:ℂ) := by
  obtain ⟨A,hA⟩ := rational_orbit_coefficients N
  refine ⟨(A.coeff i).coeff m,?_⟩
  rw [← hA,Polynomial.coeff_map,LaurentDescent.coeff_complexify]

end OggCES.J0.OrbitReciprocity
