import OggCES.MarkedEisensteinQuotients
import OggCES.PrimePowerTowerGalois

section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open Matrix CongruenceSubgroup ResidueEisenstein
open scoped MatrixGroups
attribute [local instance] Gamma_normal

abbrev divisibleMarks (m : ℕ+) := {i : Fin ((m:ℕ)+1) // 2 < i.val ∧ i.val ∣ (m:ℕ)}

def markLevel {m : ℕ+} (i : divisibleMarks m) : ℕ+ := ⟨i.val,by have := i.property.1; omega⟩

def markedValues (m : ℕ+) : Set tower :=
  Set.range fun u : divisibleMarks m × divisibleMarks m ↦
    (generator (markLevel u.1) (markLevel u.2) u.2.property.1).value

private theorem mem_marks {m M D : ℕ+} (dM : (M:ℕ) ∣ m) (dD : (D:ℕ) ∣ m)
    (hM : 2 < (M:ℕ)) (hD : 2 < (D:ℕ)) : (generator M D hD).value ∈ markedValues m := by
  let i : divisibleMarks m := ⟨⟨M,Nat.lt_succ_of_le (Nat.le_of_dvd m.property dM)⟩,hM,dM⟩
  let j : divisibleMarks m := ⟨⟨D,Nat.lt_succ_of_le (Nat.le_of_dvd m.property dD)⟩,hD,dD⟩
  exact ⟨(i,j),rfl⟩

private theorem fixed_mark {m : ℕ+} {x : tower} (hx : x ∈ markedValues m) :
    x ∈ principalFixed m := by
  obtain ⟨⟨i,j⟩,rfl⟩ := hx
  intro g hg
  have eqm (k : divisibleMarks m) : (reduceSL (markLevel k) g).val = ((1:ℤˣ):ℤ) • 1 := by
    have mem : g ∈ Gamma (markLevel k) := TraceCongruence.gamma_anti k.property.2 hg
    rw [show reduceSL (markLevel k) g = 1 from Gamma_mem'.mp mem]
    simp
  simpa using generator_scalar (markLevel i) (markLevel j) j.property.1 g 1 1 (eqm i) (eqm j)

theorem scalar_matrix {M : ℕ} {g : SL(2,ℤ)} (h : g ∈ (Gamma0 M).normalCore) (s : ℤˣ)
    (eq : (g 0 0 : ZMod M) = ((s:ℤ):ZMod M)) : (reduceSL M g).val = (s:ℤ) • 1 := by
  obtain ⟨b,c,d⟩ := gammaZeroCore_entries h
  ext i j
  change (g i j : ZMod M) = ((s:ℤ) • (1 : Matrix (Fin 2) (Fin 2) (ZMod M))) i j
  fin_cases i <;> fin_cases j <;> simp [zsmul_eq_mul,eq,b,c,← d]

private theorem sign_at_prime {m : ℕ+} {g : SL(2,ℤ)} (hg : g ∈ (Gamma0 ((m:ℕ)^2)).normalCore)
    (p k : ℕ) (hp : p.Prime) (dv : p^k ∣ m) :
    ∃ s : ℤˣ, (g 0 0 : ZMod (p^k)) = (s:ℤ) ∧ (reduceSL (p^k) g).val = (s:ℤ) • 1 := by
  have q : p^(k+k) ∣ (m:ℕ)^2 := by
    simpa only [pow_add,pow_two] using Nat.mul_dvd_mul dv dv
  have h := gammaZeroCore_antitone q hg
  obtain ⟨b,_,d⟩ := gammaZeroCore_entries h
  have e := congrArg (Int.cast (R := ZMod (p^(k+k)))) ((Matrix.det_fin_two g.val).symm.trans g.property)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_one] at e
  rw [b,zero_mul,sub_zero,← d,← pow_two] at e
  have small := gammaZeroCore_antitone (dv.trans (dvd_pow_self (m:ℕ) (by decide : 2 ≠ 0))) hg
  rcases local_square_root_sign hp (g 0 0) e with plus|minus
  · exact ⟨1,by simpa using plus,scalar_matrix small 1 (by simpa using plus)⟩
  · exact ⟨-1,by simpa using minus,scalar_matrix small (-1) (by simpa using minus)⟩

theorem signs_agree {m M D : ℕ+} {g : SL(2,ℤ)} (fixed : ∀ x ∈ markedValues m, modularSlash g x = x)
    (dM : (M:ℕ) ∣ m) (dD : (D:ℕ) ∣ m) (hM : 2 < (M:ℕ)) (hD : 2 < (D:ℕ)) {s t : ℤˣ}
    (hm : (reduceSL M g).val = (s:ℤ) • 1) (hd : (reduceSL D g).val = (t:ℤ) • 1) : s=t := by
  let x := (generator M D hD).value
  have e := (generator_scalar M D hD g s t hm hd).symm.trans (fixed x (mem_marks dM dD hM hD))
  have nz := generator_ne_zero M D hM hD
  have eq : (((s*t:ℤˣ):ℤ):tower) = 1 := (mul_right_cancel₀ nz) (e.trans (one_mul x).symm)
  have ct : CharZero PuiseuxAmbient :=
    (RingHom.charZero_iff (ϕ := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective).mp inferInstance
  let _ : CharZero PuiseuxAmbient := ct
  let _ : CharZero tower := tower.subtype.charZero
  rcases Int.units_eq_one_or s with hs|hs <;> rcases Int.units_eq_one_or t with ht|ht <;>
    subst_vars <;> first | rfl | exact (by norm_num at eq)

theorem small_signs {n : ℕ} (hn : n ≤ 2) (pos : 0 < n) (s t : ℤˣ) :
    ((s:ℤ): ZMod n) = ((t:ℤ):ZMod n) := by
  interval_cases n <;> rcases Int.units_eq_one_or s with hs|hs <;>
    rcases Int.units_eq_one_or t with ht|ht <;> subst_vars <;> decide

private theorem same_sign {m : ℕ+} {g : SL(2,ℤ)} (hg : g ∈ (Gamma0 ((m:ℕ)^2)).normalCore)
    (fixed : ∀ x ∈ markedValues m, modularSlash g x = x) :
    ∃ s : ℤˣ, (g 0 0 : ZMod m) = ((s:ℤ):ZMod m) := by
  have combine (s : ℤˣ) (agree : ∀ p k : ℕ, p.Prime → p^k ∣ m → 2 < p^k →
      (g 0 0 : ZMod (p^k)) = (s:ℤ)) : (g 0 0 : ZMod m) = (s:ℤ) := by
    apply sub_eq_zero.mp
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp dv
    have eq : (g 0 0 : ZMod (p^k)) = (s:ℤ) := by
      by_cases big : 2 < p^k
      · exact agree p k hp dv big
      · obtain ⟨t,te,_⟩ := sign_at_prime hg p k hp dv
        exact te.trans (small_signs (by omega) (pow_pos hp.pos k) t s)
    have dt := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 0-(s:ℤ)) (p^k)).mp (by push_cast; rw [eq,sub_self])
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dt
  by_cases exist : ∃ p k : ℕ, p.Prime ∧ p^k ∣ m ∧ 2<p^k
  · obtain ⟨p,k,hp,dv,big⟩ := exist
    obtain ⟨s,_,sm⟩ := sign_at_prime hg p k hp dv
    refine ⟨s,combine s (fun q r hq dq bq ↦ ?_)⟩
    obtain ⟨t,te,tm⟩ := sign_at_prime hg q r hq dq
    have h := signs_agree (M:=primeLevel hq r) (D:=primeLevel hp k) fixed dq dv bq big tm sm
    exact h ▸ te
  · exact ⟨1,combine 1 (fun p k hp dv big ↦ (exist ⟨p,k,hp,dv,big⟩).elim)⟩

private theorem marked_stabilizer {m : ℕ+} {g : SL(2,ℤ)} (hg : g ∈ (Gamma0 ((m:ℕ)^2)).normalCore)
    (fixed : ∀ x ∈ markedValues m, modularSlash g x = x) {x : tower} (hx : x ∈ principalFixed m) :
    modularSlash g x = x := by
  obtain ⟨s,h⟩ := same_sign hg fixed
  have mat := scalar_matrix (gammaZeroCore_antitone (dvd_pow_self (m:ℕ) (by decide : 2 ≠ 0)) hg) s h
  rcases Int.units_eq_one_or s with hs|hs
  · subst s
    have one : reduceSL m g = reduceSL m 1 := Subtype.ext (by simpa using mat)
    exact (modularSlash_eq_of_coset hx ((matrix_class_iff m g 1).mpr one)).trans (modularSlash_one x)
  · subst s
    have minus : reduceSL m g = reduceSL m (-1) := Subtype.ext (by simpa [reduceSL] using mat)
    exact (modularSlash_eq_of_coset hx ((matrix_class_iff m g (-1)).mpr minus)).trans (modularSlash_negative_identity x)

/-- The finitely many rational generators supplementing the j-orbit field on this principal level. -/
def principalMarks (m : ℕ+) : Set tower := markedValues m

theorem principalMarks_finite (m : ℕ+) : (principalMarks m).Finite := Set.finite_range _

theorem principalMarks_fixed {m : ℕ+} {x : tower} (hx : x ∈ principalMarks m) (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ x.val = x.val := by
  obtain ⟨⟨i,j⟩,rfl⟩ := hx
  exact generator_galois _ _ _ _

/-- Generation of each original principal layer, including mixed levels, by
its j-orbit part and rational quotients of odd Eisenstein forms at divisors of the level. -/
theorem principal_generation (m : ℕ+) :
    principalFixed m = Subfield.closure
      (((principalFixed m ⊓ orbitTower.comap tower.subtype : Subfield tower) : Set tower) ∪ principalMarks m) := by
  let H := Gamma m ⊔ (Gamma0 ((m:ℕ)^2)).normalCore
  let ρ := modularGroupAction.comp H.subtype
  let K := Subfield.closure (((principalFixed m ⊓ orbitTower.comap tower.subtype : Subfield tower) : Set tower) ∪ principalMarks m)
  apply le_antisymm
  · have base : FiniteOrbit.fixed ρ ⊤ ≤ K := by
      intro x hx
      have fixed : x ∈ slashFixed H := by
        rw [← finiteOrbit_fixed_eq]
        intro g hg
        exact hx ⟨g,hg⟩ trivial
      have hxM : x ∈ principalFixed m := fun g hg ↦ fixed g ((le_sup_left : Gamma m ≤ H) hg)
      have hxO : x ∈ coreFixed (m^2) := fun g hg ↦ fixed g ((le_sup_right : (Gamma0 ((m:ℕ)^2)).normalCore ≤ H) hg)
      exact Subfield.subset_closure (Or.inl ⟨hxM,coreFixed_le_orbit (m^2) hxO⟩)
    have le := FiniteOrbit.fixed_pointwise_le ρ (principalMarks_finite m) K base
      (fun _ hx ↦ Subfield.subset_closure (Or.inr hx)) (fun a _ ↦
        (modularGroupAction_finite_orbit a).subset (by rintro _ ⟨h,rfl⟩; exact ⟨h.val,rfl⟩))
    intro x hx
    apply le
    intro h hh
    obtain ⟨a,ha,k,hk,e⟩ := Subgroup.mem_sup_of_normal_left.mp (H.inv_mem h.property)
    change modularSlash h.val⁻¹ x = x
    rw [← e,modularSlash_mul,hx a ha]
    apply marked_stabilizer hk _ hx
    intro y hy
    have f := hh y hy
    change modularSlash h.val⁻¹ y = y at f
    rwa [← e,modularSlash_mul,fixed_mark hy a ha] at f
  · apply Subfield.closure_le.mpr
    rintro x (h|h)
    · exact h.1
    · exact fixed_mark h

def principalAmbient (m : ℕ+) : Subfield PuiseuxAmbient := (principalFixed m).map tower.subtype

/-- Absolute Galois conjugation of coefficients preserves each full principal level. -/
theorem principal_stable (m : ℕ+) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {x : tower} (hx : x ∈ principalFixed m) :
    coefficientEquiv (complexLift σ).toRingEquiv x.val ∈ principalAmbient m := by
  let φ := (coefficientEquiv (complexLift σ).toRingEquiv).toRingHom.comp tower.subtype
  have sub : principalFixed m ≤ (principalAmbient m).comap φ := by
    rw [principal_generation]
    apply Subfield.closure_le.mpr
    rintro y (hy|hy)
    · let v : orbitTower := ⟨y.val,hy.2⟩
      have h : Subfield.inclusion orbitTower_le v ∈ principalFixed m := hy.1
      exact ⟨_,orbitGalois_mem_principalFixed σ h,rfl⟩
    · change coefficientEquiv (complexLift σ).toRingEquiv y.val ∈ principalAmbient m
      rw [principalMarks_fixed hy]
      exact ⟨y,fixed_mark hy,rfl⟩
  exact sub hx

def towerGaloisHom (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) : tower →+* tower :=
  ((coefficientEquiv (complexLift σ).toRingEquiv).toRingHom.comp tower.subtype).codRestrict _ fun x ↦ by
    obtain ⟨m,hm⟩ := exists_principal_fixed x
    obtain ⟨y,_,ey⟩ := principal_stable m σ hm
    exact ey ▸ y.property

def towerCoefficient (x : tower) (q : ℚ) : algebraicConstants :=
  ⟨x.val.coeff q,mem_algebraicClosure_iff.mpr (tower_algebraic_coefficients x q)⟩

theorem towerGaloisHom_coeff (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : tower) (q : ℚ) :
    towerCoefficient (towerGaloisHom σ x) q = σ (towerCoefficient x q) :=
  Subtype.ext (complexLift_agrees σ (towerCoefficient x q))

theorem towerGaloisHom_one (x : tower) : towerGaloisHom 1 x = x := by
  apply Subtype.ext
  ext q
  exact congrArg Subtype.val (towerGaloisHom_coeff 1 x q)

theorem towerGaloisHom_mul (σ τ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : tower) :
    towerGaloisHom (σ*τ) x = towerGaloisHom σ (towerGaloisHom τ x) := by
  apply Subtype.ext
  ext q
  exact congrArg Subtype.val ((towerGaloisHom_coeff (σ*τ) x q).trans
    ((towerGaloisHom_coeff σ (towerGaloisHom τ x) q).trans (congrArg σ (towerGaloisHom_coeff τ x q))).symm)

/-- The actual action of the absolute Galois group on the full congruence Fourier tower. -/
def towerGalois : (algebraicConstants ≃ₐ[ℚ] algebraicConstants) →* (tower ≃+* tower) where
  toFun σ := RingEquiv.ofRingHom (towerGaloisHom σ) (towerGaloisHom σ⁻¹)
    (RingHom.ext fun x ↦ (towerGaloisHom_mul σ σ⁻¹ x).symm.trans (by rw [mul_inv_cancel,towerGaloisHom_one]; rfl))
    (RingHom.ext fun x ↦ (towerGaloisHom_mul σ⁻¹ σ x).symm.trans (by rw [inv_mul_cancel,towerGaloisHom_one]; rfl))
  map_one' := RingEquiv.ext towerGaloisHom_one
  map_mul' σ τ := RingEquiv.ext (towerGaloisHom_mul σ τ)

@[simp] theorem towerGalois_coeff (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : tower) (q : ℚ) :
    towerCoefficient (towerGalois σ x) q = σ (towerCoefficient x q) := towerGaloisHom_coeff σ x q

theorem towerGalois_mem_principalFixed {m : ℕ+} (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {x : tower} (hx : x ∈ principalFixed m) : towerGalois σ x ∈ principalFixed m := by
  obtain ⟨y,hy,ey⟩ := principal_stable m σ hx
  exact (Subtype.ext ey : y = towerGalois σ x) ▸ hy

@[simp] theorem towerGalois_val (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : tower) :
    (towerGalois σ x).val = coefficientEquiv (complexLift σ).toRingEquiv x.val := rfl

private theorem restriction_inclusion {F : Type*} [Field F] {S T : Subfield F}
    (le : S ≤ T) (a : S ≃+* S) (b : T ≃+* T) (f : F ≃+* F)
    (ha : ∀ z : S, (a z).val = f z.val) (hb : ∀ z : T, (b z).val = f z.val) (z : S) :
    b (Subfield.inclusion le z) = Subfield.inclusion le (a z) :=
  Subtype.ext ((hb _).trans (ha z).symm)

private theorem orbit_galois_val (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : orbitTower) :
    (orbitGalois σ x).val = coefficientEquiv (complexLift σ).toRingEquiv x.val := rfl

theorem towerGalois_orbit (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : orbitTower) :
    towerGalois σ (Subfield.inclusion orbitTower_le x) = Subfield.inclusion orbitTower_le (orbitGalois σ x) :=
  restriction_inclusion (S := orbitTower) (T := tower) orbitTower_le (orbitGalois σ) (towerGalois σ)
    (coefficientEquiv (complexLift σ).toRingEquiv) (orbit_galois_val σ) (towerGalois_val σ) x

/-- All explicit marked coordinates in the common Fourier field. -/
def allPrincipalMarks : Set PuiseuxAmbient := ⋃ m : ℕ+, tower.subtype '' principalMarks m

/-- The full congruence Fourier tower is generated over the j-orbit field by
the marked rational coordinates, at all levels simultaneously. -/
theorem tower_generation : tower = Subfield.closure ((orbitTower : Set PuiseuxAmbient) ∪ allPrincipalMarks) := by
  let K := Subfield.closure ((orbitTower : Set PuiseuxAmbient) ∪ allPrincipalMarks)
  apply le_antisymm
  · intro x hx
    let y : tower := ⟨x,hx⟩
    obtain ⟨m,hm⟩ := exists_principal_fixed y
    have le : principalFixed m ≤ K.comap tower.subtype := by
      rw [principal_generation]
      apply Subfield.closure_le.mpr
      rintro z (hz|hz)
      · exact Subfield.subset_closure (Or.inl hz.2)
      · exact Subfield.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨m,z,hz,rfl⟩))
    exact le hm
  · apply Subfield.closure_le.mpr
    rintro _ (hz|hz)
    · exact orbitTower_le hz
    · obtain ⟨_,z,_,rfl⟩ := Set.mem_iUnion.mp hz
      exact z.property

/-- Restriction of the full action to the original (possibly mixed) principal level. -/
def principalGalois (m : ℕ+) : (algebraicConstants ≃ₐ[ℚ] algebraicConstants) →* (principalFixed m ≃+* principalFixed m) where
  toFun σ := {
    toFun x := ⟨towerGalois σ x.val,towerGalois_mem_principalFixed σ x.property⟩
    invFun x := ⟨towerGalois σ⁻¹ x.val,towerGalois_mem_principalFixed σ⁻¹ x.property⟩
    left_inv x := Subtype.ext ((congrArg (fun e : tower ≃+* tower ↦ e x.val)
      (show towerGalois σ⁻¹ * towerGalois σ = 1 by rw [← map_mul,inv_mul_cancel,map_one])))
    right_inv x := Subtype.ext ((congrArg (fun e : tower ≃+* tower ↦ e x.val)
      (show towerGalois σ * towerGalois σ⁻¹ = 1 by rw [← map_mul,mul_inv_cancel,map_one])))
    map_add' x y := Subtype.ext (map_add (towerGalois σ) x.val y.val)
    map_mul' x y := Subtype.ext (map_mul (towerGalois σ) x.val y.val) }
  map_one' := RingEquiv.ext fun x ↦ Subtype.ext (congrArg (fun e : tower ≃+* tower ↦ e x.val) (map_one towerGalois))
  map_mul' σ τ := RingEquiv.ext fun x ↦ Subtype.ext (congrArg (fun e : tower ≃+* tower ↦ e x.val) (map_mul towerGalois σ τ))

@[simp] theorem principalGalois_val (m : ℕ+) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : principalFixed m) :
    (principalGalois m σ x).val = towerGalois σ x.val := rfl

end OggCES.J0.CongruenceFourier
