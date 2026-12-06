import OggCES.ComplexLevelLattices

/-! Complex homotheties of the two period lattices are exactly the
changes of basis in the classical congruence group Γ₀(N). -/

section
noncomputable section
namespace OggCES.J0.Periods
open Complex UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ComplexConjugate

private theorem orientation {z w : ℍ} {u : ℂ} (nu : u≠0) {a b c d : ℤ}
    (num : u*(w:ℂ)=period z a b) (den : u=period z c d) : 0<a*d-b*c := by
  have id : (u*(w:ℂ))*conj u=(Complex.normSq u:ℂ)*(w:ℂ) := by rw [← Complex.mul_conj]; ring
  rw [num] at id
  have eqn : (Complex.normSq u)*w.im=((a:ℝ)*d-b*c)*z.im := by
    calc
      _ = ((period z a b)*conj u).im := by rw [id]; simp [Complex.mul_im]
      _ = _ := by rw [den]; simp [period,Complex.mul_im,Complex.mul_re]; ring
  have positive : 0<(a:ℝ)*d-b*c := pos_of_mul_pos_left (eqn ▸ mul_pos (Complex.normSq_pos.mpr nu) w.im_pos) z.im_pos.le
  exact_mod_cast positive

theorem gammaZero_of_equivalent {n : ℕ} {z w : ℍ} (eqv : equivalent n z w) :
    ∃ g : SL(2,ℤ), g∈Gamma0 n ∧ g • z=w := by
  obtain ⟨u,nu,full,mark⟩ := eqv
  have gen1 (t : ℍ) : (t:ℂ)∈lattice 1 t := ⟨1,0,one_dvd _,by simp [period]⟩
  have gen2 (m : ℕ) (t : ℍ) : (1:ℂ)∈lattice m t := ⟨0,1,dvd_zero _,by simp [period]⟩
  obtain ⟨a,b,_,num⟩ := (full _).mpr (gen1 w)
  obtain ⟨c,d,level,den'⟩ := (mark _).mpr (gen2 n w)
  have den : u=period z c d := by simpa using den'
  have rep (r s : ℤ) : ∃ x y : ℤ, period z r s=u*period w x y := by
    let v := period z r s/u
    have val : u*v=period z r s := by dsimp [v]; field_simp
    have mem : v∈lattice 1 w := (full _).mp (val ▸ (period_mem 1 z r s).mpr (one_dvd _))
    obtain ⟨x,y,_,h⟩ := mem
    exact ⟨x,y,val.symm.trans (congrArg (u*·) h)⟩
  obtain ⟨e,f,ef⟩ := rep 1 0
  obtain ⟨s,t,st⟩ := rep 0 1
  obtain ⟨ef1,ef0⟩ := independent z (ef.trans (change_period num den e f))
  obtain ⟨st0,st1⟩ := independent z (st.trans (change_period num den s t))
  have unit : (a*d-b*c)*(e*t-f*s)=1 := by
    calc
      _ = (e*a+f*c)*(s*b+t*d)-(e*b+f*d)*(s*a+t*c) := by ring
      _ = 1 := by rw [← ef1,← ef0,← st0,← st1]; decide
  have det : a*d-b*c=1 := (Int.eq_one_or_neg_one_of_mul_eq_one unit).resolve_right (by
    have pos := orientation nu num den; omega)
  let g : SL(2,ℤ) := ⟨!![a,b;c,d],by simpa only [det_fin_two_of] using det⟩
  refine ⟨g,Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr level),?_⟩
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  change period z a b/period z c d=(w:ℂ)
  rw [← den,← num]
  field_simp

theorem equivalent_iff (n : ℕ) (z w : ℍ) :
    equivalent n z w ↔ ∃ g : SL(2,ℤ), g∈Gamma0 n ∧ g • z=w :=
  ⟨gammaZero_of_equivalent,fun ⟨g,h,e⟩ ↦ e ▸ equivalent_of_gammaZero n z g h⟩

end OggCES.J0.Periods
