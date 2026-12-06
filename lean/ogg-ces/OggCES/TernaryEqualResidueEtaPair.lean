import OggCES.TernaryEtaPairUnits

/-! # Pairs of eta factors at level divisors with equal nonzero residues modulo three -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open Matrix CongruenceSubgroup ModularForm UpperHalfPlane CubicCharacter IntegralFourier FourierDivisor
open scoped MatrixGroups

private theorem same_multiplier {s t : ℕ} {g h k : SL(2,ℤ)}
    (same : (s:ZMod 3)=(t:ZMod 3)) (unit : (t:ZMod 3)≠0)
    (a : DilationRel s g h) (b : DilationRel t g k) : thetaTwo h=thetaTwo k := by
  let π : SL(2,ℤ) →* SL(2,ZMod 3) := SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
  have eqn : π h=π k := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (h i j : ZMod 3)=(k i j : ZMod 3)
    fin_cases i <;> fin_cases j
    · exact congrArg (Int.castRingHom (ZMod 3)) (a.1.trans b.1.symm)
    · simp [a.2.1,b.2.1,same]
    · apply mul_left_cancel₀ unit
      have eqn := congrArg (Int.castRingHom (ZMod 3)) (a.2.2.1.symm.trans b.2.2.1)
      simpa [same] using eqn
    · exact congrArg (Int.castRingHom (ZMod 3)) (a.2.2.2.trans b.2.2.2.symm)
  have principal : h*k⁻¹ ∈ Gamma 3 := Gamma_mem'.mpr (by change π (h*k⁻¹)=1; rw [map_mul,map_inv,eqn,mul_inv_cancel])
  have e := modular_complex_trivial_on_principal thetaTwo principal
  rwa [map_mul,map_inv,mul_inv_eq_one] at e

private theorem transformed_dilation {d : ℕ} (dp : 0<d) {g h : SL(2,ℤ)}
    (rel : DilationRel d g h) (z : ℍ) :
    ((thetaTwo h).val:ℂ)*eta ((d:ℂ)*(g • z : ℍ))^8 =
      ((g 1 0:ℂ)*z+g 1 1)^4 * eta ((d:ℂ)*z)^8 := by
  have hden : (h 1 0:ℂ)*(dilatePoint d dp z)+h 1 1=(g 1 0:ℂ)*z+g 1 1 := by
    change (h 1 0:ℂ)*((d:ℂ)*z)+h 1 1=_
    rw [rel.2.2.1,rel.2.2.2]
    push_cast
    ring
  have e := eta_eighth_transform h (dilatePoint d dp z)
  rw [← CDT.Ihara.dilation_smul dp rel,hden] at e
  exact e

private theorem equal_residue_invariant {N s t : ℕ} (sp : 0<s) (tp : 0<t)
    (ds : s∣N) (dt : t∣N) (same : (s:ZMod 3)=(t:ZMod 3)) (unit : (t:ZMod 3)≠0)
    {g : SL(2,ℤ)} (hg : g ∈ Gamma0 N) (z : ℍ) :
    (eta ((s:ℂ)*(g • z : ℍ))/eta ((t:ℂ)*(g • z : ℍ)))^8 =
      (eta ((s:ℂ)*z)/eta ((t:ℂ)*z))^8 := by
  have lower (d : ℕ) (hd : d∣N) : g ∈ Gamma0 (d*1) := by
    rw [mul_one,Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.natCast_dvd_natCast.mpr hd).trans (GoodHecke.lower_iff.mp hg)
  obtain ⟨h,⟨_,rh⟩,_⟩ := dilation_existsUnique sp g (lower s ds)
  obtain ⟨k,⟨_,rk⟩,_⟩ := dilation_existsUnique tp g (lower t dt)
  have eh := transformed_dilation sp rh z
  have ek := transformed_dilation tp rk z
  rw [same_multiplier same unit rh rk] at eh
  rw [div_pow,div_pow,← mul_div_mul_left _ _ (show ((thetaTwo k).val:ℂ)≠0 from Units.ne_zero _),eh,ek]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (UpperHalfPlane.denom_ne_zero g z))

/-- The normalized Euler exponents of (η(sz)/η(tz))⁸ are realized by a
rational modular unit when s and t are level divisors congruent to the
same unit modulo three. Neither divisibility direction between s and t is needed. -/
theorem equal_residue_pair_mem {N s t : ℕ} (np : 0<N) (ds : s∣N) (dt : t∣N)
    (same : (s:ZMod 3)=(t:ZMod 3)) (unit : (t:ZMod 3)≠0) : pairPattern s t ∈ realized np := by
  have hs := Nat.mem_divisors.mpr ⟨ds,np.ne'⟩
  have ht := Nat.mem_divisors.mpr ⟨dt,np.ne'⟩
  have multiple : (3:ℤ) ∣ (s:ℤ)-(t:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using sub_eq_zero.mpr same
  obtain ⟨b,hb⟩ := multiple
  have ord : (∑ d ∈ N.divisors, (d:ℤ)*(8*pair s t d))=24*b := by
    rw [weighted_pair hs ht (fun d ↦ (d:ℤ)) 8,hb]
    ring
  have rep : etaProduct N (fun k ↦ 8*pair s t k) =
      fun z : ℍ ↦ (eta ((s:ℂ)*z)/eta ((t:ℂ)*z))^8 := funext fun z ↦ pair_product hs ht 8 z
  obtain ⟨f,_,hz,hp⟩ := rational_eta_eight np _ (pair_sum hs ht) b ord (by
    rw [rep]
    exact fun _ hg z ↦ equal_residue_invariant (Nat.pos_of_dvd_of_pos ds np) (Nat.pos_of_dvd_of_pos dt np) ds dt same unit hg z)
  refine ⟨f,hz,funext fun n ↦ ?_⟩
  cases n with
  | zero => change 0=pairPattern s t 0; simp [pairPattern,indicator]
  | succ n =>
    rw [hp _ (Nat.succ_pos n),pair_euler hs ht]
    simp [pairPattern,indicator,apply_ite Int.cast]

end OggCES.J0.TernaryUnits

