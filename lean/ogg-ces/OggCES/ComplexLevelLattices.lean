import OggCES.ComplexPlanePoints

/-! The lattice chain of a complex elliptic curve with cyclic level and
its transformation under a change of oriented period basis. -/

section
noncomputable section
namespace OggCES.J0.Periods
open Complex UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups

def period (z : ℍ) (a b : ℤ) : ℂ := (a:ℂ)*(z:ℂ)+b

theorem independent (z : ℍ) {a b c d : ℤ} (h : period z a b=period z c d) : a=c ∧ b=d := by
  have im : (a:ℝ)*z.im=(c:ℝ)*z.im := by simpa [period,Complex.mul_im] using congrArg Complex.im h
  have ac : a=c := by exact_mod_cast mul_right_cancel₀ z.im_pos.ne' im
  subst c
  exact ⟨rfl,by simpa [period] using h⟩

def lattice (n : ℕ) (z : ℍ) : AddSubgroup ℂ where
  carrier := {x | ∃ a b : ℤ, (n:ℤ)∣a ∧ x=period z a b}
  zero_mem' := ⟨0,0,dvd_zero _,by simp [period]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,ha,rfl⟩ ⟨c,d,hc,rfl⟩
    exact ⟨a+c,b+d,dvd_add ha hc,by simp only [period,Int.cast_add]; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,ha,rfl⟩
    exact ⟨-a,-b,dvd_neg.mpr ha,by simp [period]; ring⟩

theorem period_mem (n : ℕ) (z : ℍ) (a b : ℤ) : period z a b∈lattice n z ↔ (n:ℤ)∣a := by
  constructor
  · rintro ⟨c,d,dc,e⟩
    exact (independent z e).1.symm ▸ dc
  · exact fun h ↦ ⟨a,b,h,rfl⟩

def equivalent (n : ℕ) (z w : ℍ) : Prop :=
  ∃ u : ℂ, u≠0 ∧ (∀ x, u*x∈lattice 1 z ↔ x∈lattice 1 w) ∧
    ∀ x, u*x∈lattice n z ↔ x∈lattice n w

theorem change_period {z w : ℍ} {u : ℂ} {a b c d : ℤ}
    (num : u*(w:ℂ)=period z a b) (den : u=period z c d) (r s : ℤ) :
    u*period w r s=period z (r*a+s*c) (r*b+s*d) := by
  calc
    _ = (r:ℂ)*(u*(w:ℂ))+(s:ℂ)*u := by unfold period; ring
    _ = _ := by rw [num,den]; unfold period; push_cast; ring

theorem lattice_change {n : ℕ} {z w : ℍ} {u : ℂ} (nu : u≠0)
    {a b c d : ℤ} (num : u*(w:ℂ)=period z a b) (den : u=period z c d)
    (det : a*d-b*c=1) (level : (n:ℤ) ∣ c) (x : ℂ) :
    u*x∈lattice n z ↔ x∈lattice n w := by
  constructor
  · rintro ⟨r,s,dr,eqn⟩
    refine ⟨r*d-s*c,s*a-r*b,dvd_sub (dvd_mul_of_dvd_left dr _) (dvd_mul_of_dvd_right level _),?_⟩
    apply mul_left_cancel₀ nu
    rw [eqn,change_period num den]
    have er : r=(r*d-s*c)*a+(s*a-r*b)*c := by linear_combination -r*det
    have es : s=(r*d-s*c)*b+(s*a-r*b)*d := by linear_combination -s*det
    exact congrArg₂ (period z) er es
  · rintro ⟨r,s,dr,rfl⟩
    exact ⟨r*a+s*c,r*b+s*d,dvd_add (dvd_mul_of_dvd_left dr _) (dvd_mul_of_dvd_right level _),change_period num den _ _⟩

theorem equivalent_of_gammaZero (n : ℕ) (z : ℍ) (g : SL(2,ℤ)) (hg : g ∈ Gamma0 n) :
    equivalent n z (g • z) := by
  let u := period z (g 1 0) (g 1 1)
  have det : g 0 0*g 1 1-g 0 1*g 1 0=1 := by simpa only [det_fin_two] using g.property
  have nu : u≠0 := by
    intro eqn
    have both := independent z (show period z (g 1 0) (g 1 1)=period z 0 0 by simpa [u,period] using eqn)
    rw [both.1,both.2] at det
    omega
  have num : u*((g • z:ℍ):ℂ)=period z (g 0 0) (g 0 1) := by
    rw [coe_specialLinearGroup_apply]
    change u*(period z (g 0 0) (g 0 1)/u) = _
    field_simp
  refine ⟨u,nu,lattice_change nu num rfl det (one_dvd _),lattice_change nu num rfl det ?_⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp hg)

end OggCES.J0.Periods
