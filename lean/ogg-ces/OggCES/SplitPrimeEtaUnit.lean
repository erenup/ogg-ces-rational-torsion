import OggCES.PrimitiveSharpEta

/-! # The sixth power of the eta ratio at a split odd prime -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open ModularCurve ModularForm UpperHalfPlane CongruenceSubgroup IntegralFourier FourierDivisor
  PadicDisc CubicDescent UpstreamModular

private theorem sharpExp_dvd_six {p : ℕ} (res : p%4=1) : sharpExp p∣6 := by
  have four : 4∣sharpIndex p := Nat.dvd_gcd (by omega) (by decide)
  have bound := Nat.le_of_dvd (by decide : 0<12) (sharpIndex_dvd_twelve p)
  have pos := sharpIndex_pos p
  have eight : sharpIndex p≠8 := fun e ↦ (by decide : ¬8∣12) (e ▸ sharpIndex_dvd_twelve p)
  have cases : sharpIndex p=4 ∨ sharpIndex p=12 := by omega
  rcases cases with eqn | eqn <;> norm_num [sharpExp_def,eqn]

/-- At p ≡ 1 modulo four the rational eta unit in the manuscript is
(η(z)/η(pz))⁶, with order (1−p)/4 and zero normalized binary Euler pattern. -/
theorem split_sixth_eta_unit {p : ℕ} (pp : 0<p) (res : p%4=1) :
    ∃ u : Functions p, RationalUnit.RepresentsUnit u (fun z ↦ etaRatio p z^6) ∧
      openDivisor pp.ne' u=0 ∧ 4*cuspOrder u=1-(p:ℤ) ∧ rationalFourierPattern 2 p u=0 := by
  let : NeZero p := ⟨pp.ne'⟩
  obtain ⟨m,hm⟩ := sharpExp_dvd_six res
  have shape (z : ℍ) : sharpUnitFun p z=etaRatio p z^sharpExp p := by
    rw [sharpUnitFun_apply,coe_heckeDiagMatrix_smul pp.ne']
    rfl
  have inv (g) (hg : g∈Gamma0 p) (z : ℍ) : etaRatio p (g • z)^6=etaRatio p z^6 := by
    rw [hm,pow_mul,pow_mul,← shape,← shape,sharpUnitInvariant p g hg]
  have ord : 4*(-((p/4:ℕ):ℤ))=1-(p:ℤ) := by omega
  have weight : (1-(p:ℤ))*(6:ℤ)=24*(-((p/4:ℕ):ℤ)) := by linear_combination -6*ord
  obtain ⟨u,rep,unit,co,pat⟩ := lift_eta_pair pp (dvd_refl p) (by decide : 6∣24) _ weight inv
  refine ⟨u,rep,unit,by rw [co]; exact ord,?_⟩
  funext n
  rw [pat]
  simp [show (6:ZMod 2)=0 by decide]

/-- No rational scalar times a square has the divisor of the sixth eta
unit. If it did, Ogg's cusp-difference formula would force 8 to divide
gcd(p−1,12). -/
theorem nonsquare_of_sixth_eta_order {p : ℕ} [Fact p.Prime] (f : Functions p)
    (unit : openDivisor (NeZero.ne p) f=0) (order : 4*cuspOrder f=1-(p:ℤ))
    (c : ℚˣ) (h : Functions p) :
    f≠Additive.ofMul (Units.map (algebraMap ℚ (jField p)).toMonoidHom c)+2 • h := by
  intro eqn
  have dv := congrArg (openDivisor (NeZero.ne p)) eqn
  rw [unit,map_add,map_nsmul,rational_constant_open_divisor (NeZero.pos p),zero_add] at dv
  have du : openDivisor (NeZero.ne p) h=0 := by
    apply IsAddTorsionFree.nsmul_right_injective (n:=2) (by decide)
    simpa using dv.symm
  obtain ⟨m,hm⟩ := eisensteinNumerator_dvd_cuspOrder p h du
  have co := congrArg (cuspOrderHom p) eqn
  rw [map_add,map_nsmul] at co
  change cuspOrder f=cuspOrder (Additive.ofMul (Units.map (algebraMap ℚ (jField p)).toMonoidHom c))+2 • cuspOrder h at co
  rw [rational_constant_cuspOrder,zero_add,nsmul_eq_mul,hm] at co
  rw [co] at order
  have prime := (Fact.out : p.Prime)
  have id : (sharpIndex p:ℤ)*(eisensteinNumerator p:ℤ)=(p:ℤ)-1 := by
    simpa only [Nat.cast_mul,Nat.cast_sub prime.one_le,Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ℤ) (sharpIndex_mul_eisensteinNumerator p)
  have nz : (eisensteinNumerator p:ℤ)≠0 := by
    intro e
    have large := prime.one_lt
    rw [e,mul_zero] at id
    omega
  have cancel : (eisensteinNumerator p:ℤ)*(8*m)=(eisensteinNumerator p:ℤ)*(-(sharpIndex p:ℤ)) := by
    linear_combination order+id
  have eq8 := mul_left_cancel₀ nz cancel
  have eight : (8:ℤ)∣(sharpIndex p:ℤ) := ⟨-m,by linarith only [eq8]⟩
  exact (by decide : ¬(8:ℤ)∣12) (eight.trans (by exact_mod_cast sharpIndex_dvd_twelve p))

end OggCES.J0.DyadicCharacter

