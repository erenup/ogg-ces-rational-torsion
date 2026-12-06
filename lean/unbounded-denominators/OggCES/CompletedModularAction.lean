module

public import OggCES.PrincipalFixedTower

/-! The congruence completion of SL₂(ℤ) acts on the arithmetic modular
function tower. Its elements are compatible finite residue classes, and each
operation on a tower element can be computed at any one of its fixing levels. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier
open Function CongruenceSubgroup
open scoped MatrixGroups

attribute [local instance] Gamma_normal

abbrev principalQuotient (n : ℕ+) := SL(2,ℤ) ⧸ Gamma n

/-- The projection from a divisible principal level to a smaller one. -/
def lowerClass {n m : ℕ+} (d : (n:ℕ) ∣ (m:ℕ)) : principalQuotient m →* principalQuotient n :=
  QuotientGroup.map (Gamma m) (Gamma n) (MonoidHom.id _) (TraceCongruence.gamma_anti d)

@[simp] theorem lowerClass_mk {n m : ℕ+} (d : (n:ℕ) ∣ (m:ℕ)) (g : SL(2,ℤ)) :
    lowerClass d (QuotientGroup.mk' (Gamma m) g) = QuotientGroup.mk' (Gamma n) g := rfl

/-- The inverse limit over divisibility of the finite principal quotients. -/
def completedGroup : Subgroup (∀ n : ℕ+, principalQuotient n) where
  carrier := {s | ∀ (n m : ℕ+) (d : (n:ℕ) ∣ (m:ℕ)), lowerClass d (s m) = s n}
  one_mem' := fun _ _ _ ↦ map_one _
  mul_mem' {_ _} ha hb n m d := (map_mul _ _ _).trans (congrArg₂ (·*·) (ha n m d) (hb n m d))
  inv_mem' {_} ha n m d := (map_inv _ _).trans (congrArg Inv.inv (ha n m d))

def integralToCompletion : SL(2,ℤ) →* completedGroup where
  toFun g := ⟨fun n ↦ QuotientGroup.mk' (Gamma n) g,fun _ _ _ ↦ rfl⟩
  map_one' := Subtype.ext (funext fun n ↦ map_one (QuotientGroup.mk' (Gamma n)))
  map_mul' g h := Subtype.ext (funext fun n ↦ map_mul (QuotientGroup.mk' (Gamma n)) g h)

/-- Residues at all principal levels distinguish integral matrices. -/
theorem integralToCompletion_injective : Injective integralToCompletion := by
  apply (injective_iff_map_eq_one _).mpr
  intro g zero
  have mem (n : ℕ+) : g ∈ Gamma n := (QuotientGroup.eq_one_iff g).mp
    (congrArg (fun s : completedGroup ↦ s.val n) zero)
  have vanish (v : ℤ) (h : ∀ n : ℕ+, (v : ZMod (n:ℕ)) = 0) : v = 0 := by
    let m : ℕ+ := ⟨v.natAbs+1,Nat.succ_pos _⟩
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd v (m:ℕ)).mp (h m)
    have d : v.natAbs+1 ∣ v.natAbs := Int.natAbs_dvd_natAbs.mpr dvd
    by_contra ne
    have pos := Int.natAbs_pos.mpr ne
    have := Nat.le_of_dvd pos d
    omega
  have entry (n : ℕ+) (i j : Fin 2) : (((g i j - (1 : SL(2,ℤ)) i j) : ℤ) : ZMod (n:ℕ)) = 0 := by
    have e := congrArg (fun t : SL(2,ZMod (n:ℕ)) ↦ t i j) (Gamma_mem'.mp (mem n))
    fin_cases i <;> fin_cases j <;> simpa using sub_eq_zero.mpr e
  ext i j
  exact sub_eq_zero.mp (vanish _ (fun n ↦ entry n i j))

theorem represents_below (s : completedGroup) {n m : ℕ+} (d : (n:ℕ) ∣ (m:ℕ)) {g : SL(2,ℤ)}
    (hg : QuotientGroup.mk' (Gamma m) g = s.val m) : QuotientGroup.mk' (Gamma n) g = s.val n :=
  (congrArg (lowerClass d) hg).trans (s.property n m d)

/-- A simultaneous integral lift exists for every finite list of levels. -/
theorem finite_lift (s : completedGroup) (T : Finset ℕ+) :
    ∃ g : SL(2,ℤ), ∀ n ∈ T, QuotientGroup.mk' (Gamma n) g = s.val n := by
  classical
  let m : ℕ+ := ∏ n ∈ T, n
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (Gamma m) (s.val m)
  refine ⟨g,fun n hn ↦ represents_below s ?_ hg⟩
  have eq : (m:ℕ) = ∏ k ∈ T, (k:ℕ) := map_prod PNat.coeMonoidHom _ _
  rw [eq]
  exact Finset.dvd_prod_of_mem (fun k : ℕ+ ↦ (k:ℕ)) hn

def liftAt (s : completedGroup) (n : ℕ+) : SL(2,ℤ) :=
  (QuotientGroup.mk'_surjective (Gamma n) (s.val n)).choose

private theorem liftAt_class (s : completedGroup) (n : ℕ+) :
    QuotientGroup.mk' (Gamma n) (liftAt s n) = s.val n :=
  (QuotientGroup.mk'_surjective (Gamma n) (s.val n)).choose_spec

def applyAt (s : completedGroup) (x : tower) : tower :=
  modularSlash (liftAt s (exists_principal_fixed x).choose) x

private theorem applyAt_lift (s : completedGroup) {n : ℕ+} {x : tower} (hx : x ∈ principalFixed n)
    {g : SL(2,ℤ)} (hg : QuotientGroup.mk' (Gamma n) g = s.val n) : applyAt s x = modularSlash g x := by
  let m := (exists_principal_fixed x).choose
  let T := m*n
  let t := liftAt s T
  have left : QuotientGroup.mk' (Gamma m) t = s.val m :=
    represents_below s (dvd_mul_right (m:ℕ) (n:ℕ)) (liftAt_class s T)
  have right : QuotientGroup.mk' (Gamma n) t = s.val n :=
    represents_below s (dvd_mul_left (n:ℕ) (m:ℕ)) (liftAt_class s T)
  exact (modularSlash_eq_of_coset (exists_principal_fixed x).choose_spec ((liftAt_class s m).trans left.symm)).trans
    (modularSlash_eq_of_coset hx (right.trans hg.symm))

private theorem applyAt_mul (s t : completedGroup) (x : tower) :
    applyAt (s*t) x = applyAt t (applyAt s x) := by
  obtain ⟨n,hx⟩ := exists_principal_fixed x
  let g := liftAt s n
  let h := liftAt t n
  have gm : QuotientGroup.mk' (Gamma n) (g*h) = (s*t).val n := by rw [map_mul,liftAt_class,liftAt_class]; rfl
  rw [applyAt_lift _ hx gm,applyAt_lift s hx (liftAt_class s n),
    applyAt_lift t (modularSlash_mem_principalFixed g hx) (liftAt_class t n),modularSlash_mul]

private theorem applyAt_one (x : tower) : applyAt 1 x = x := by
  obtain ⟨n,hx⟩ := exists_principal_fixed x
  exact (applyAt_lift (1 : completedGroup) hx (g := 1) (map_one _)).trans (modularSlash_one x)

private theorem two_level (x y : tower) : ∃ n : ℕ+, x ∈ principalFixed n ∧ y ∈ principalFixed n := by
  obtain ⟨m,hm⟩ := exists_principal_fixed x
  obtain ⟨n,hn⟩ := exists_principal_fixed y
  exact ⟨m*n,principalFixed_le (dvd_mul_right (m:ℕ) (n:ℕ)) hm,principalFixed_le (dvd_mul_left (n:ℕ) (m:ℕ)) hn⟩

/-- Slash by a compatible residue family is a field automorphism of the
entire tower, with inverse the inverse family. -/
def completedSlash (s : completedGroup) : tower ≃+* tower where
  toFun := applyAt s
  invFun := applyAt s⁻¹
  left_inv x := by rw [← applyAt_mul,mul_inv_cancel,applyAt_one]
  right_inv x := by rw [← applyAt_mul,inv_mul_cancel,applyAt_one]
  map_add' x y := by
    obtain ⟨n,hx,hy⟩ := two_level x y
    rw [applyAt_lift s ((principalFixed n).add_mem hx hy) (liftAt_class s n),
      applyAt_lift s hx (liftAt_class s n),applyAt_lift s hy (liftAt_class s n),map_add]
  map_mul' x y := by
    obtain ⟨n,hx,hy⟩ := two_level x y
    rw [applyAt_lift s ((principalFixed n).mul_mem hx hy) (liftAt_class s n),
      applyAt_lift s hx (liftAt_class s n),applyAt_lift s hy (liftAt_class s n),map_mul]

theorem completedSlash_at_level (s : completedGroup) {n : ℕ+} {x : tower} (hx : x ∈ principalFixed n)
    {g : SL(2,ℤ)} (hg : QuotientGroup.mk' (Gamma n) g = s.val n) :
    completedSlash s x = modularSlash g x := applyAt_lift s hx hg

theorem completedSlash_mem_principalFixed (s : completedGroup) {n : ℕ+} {x : tower}
    (hx : x ∈ principalFixed n) : completedSlash s x ∈ principalFixed n := by
  rw [completedSlash_at_level s hx (liftAt_class s n)]
  exact modularSlash_mem_principalFixed _ hx

@[simp] theorem completedSlash_integral (g : SL(2,ℤ)) : completedSlash (integralToCompletion g) = modularSlash g := by
  apply RingEquiv.ext
  intro x
  obtain ⟨n,hx⟩ := exists_principal_fixed x
  exact completedSlash_at_level (integralToCompletion g) hx (g := g) rfl

theorem completedSlash_mul (s t : completedGroup) (x : tower) :
    completedSlash (s*t) x = completedSlash t (completedSlash s x) := applyAt_mul s t x

/-- Inverting the argument converts the right slash into a left group action. -/
def completedGroupAction : completedGroup →* (tower ≃+* tower) where
  toFun s := completedSlash s⁻¹
  map_one' := by apply RingEquiv.ext; intro x; change applyAt (1 : completedGroup)⁻¹ x = x; rw [inv_one,applyAt_one]
  map_mul' s t := by apply RingEquiv.ext; intro x; simp only [mul_inv_rev,completedSlash_mul]; rfl

theorem completedGroupAction_integral (g : SL(2,ℤ)) :
    completedGroupAction (integralToCompletion g) = modularGroupAction g := by
  change completedSlash (integralToCompletion g)⁻¹ = modularSlash g⁻¹
  rw [← map_inv,completedSlash_integral]

end OggCES.J0.CongruenceFourier
