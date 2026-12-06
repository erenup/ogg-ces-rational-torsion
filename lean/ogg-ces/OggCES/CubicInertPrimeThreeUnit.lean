import OggCES.TernaryEtaPairUnits
import OggCES.CubicParabolicMultipliers

/-! # A rational eta unit on X₀(3p) for p congruent to minus one modulo three -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor PadicDisc CubicCharacter ModularForm UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

private theorem inverse_multiplier {p : ℕ} (res : (p:ZMod 3)=-1) (g h : Gamma0 3)
    (rel : DilationRel p g.val h.val) : thetaB g*thetaB h=1 := by
  change exponentRoot (combination (M:=3) (by decide) dvd_rfl (-1) (-1) g)*
    exponentRoot (combination (M:=3) (by decide) dvd_rfl (-1) (-1) h)=1
  rw [← map_mul,← map_one exponentRoot]
  apply congrArg exponentRoot
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul,toAdd_one,combination_apply,combination_apply]
  have hd : (3:ℤ)∣h.val 1 0 := GoodHecke.lower_iff.mp h.property
  have c : g.val 1 0 / 3=(p:ℤ)*(h.val 1 0/3) := by rw [rel.2.2.1,Int.mul_ediv_assoc _ hd]
  change (-1:ZMod 3)*((g.val 0 1:ZMod 3)*g.val 1 1)+(-1)*(((g.val 1 0/3:ℤ):ZMod 3)*g.val 0 0)+
    ((-1)*((h.val 0 1:ZMod 3)*h.val 1 1)+(-1)*(((h.val 1 0/3:ℤ):ZMod 3)*h.val 0 0))=0
  rw [c,rel.2.1,rel.1,rel.2.2.2]
  push_cast
  rw [res]
  ring

private theorem double_quotient {p : ℕ} (pp : 0<p) (res : (p:ZMod 3)=-1)
    {g : SL(2,ℤ)} (hg : g∈Gamma0 (p*3)) (z : ℍ) :
    etaQuotient (g • z)*etaQuotient (dilatePoint p pp (g • z)) =
      etaQuotient z*etaQuotient (dilatePoint p pp z) := by
  obtain ⟨h,⟨mem,rel⟩,_⟩ := dilation_existsUnique pp g hg
  have lo : g∈Gamma0 3 := GoodHecke.lower_iff.mpr
    ((Int.natCast_dvd_natCast.mpr (dvd_mul_left 3 p)).trans (GoodHecke.lower_iff.mp hg))
  let G : Gamma0 3 := ⟨g,lo⟩
  let H : Gamma0 3 := ⟨h,mem.1⟩
  have c : ((thetaB G).val:ℂ)*((thetaB H).val:ℂ)=1 := congrArg (fun x : MuThree => (x.val:ℂ)) (inverse_multiplier res G H rel)
  rw [CDT.Ihara.dilation_smul pp rel,etaQuotient_transform G,etaQuotient_transform H]
  linear_combination (etaQuotient z*etaQuotient (dilatePoint p pp z))*c

/-- The divisors at 1 and p enter with positive weight, those at 3 and
3p with negative weight. The two cubic multipliers cancel. -/
theorem inert_three_unit {p : ℕ} (pp : 0<p) (res : (p:ZMod 3)=-1) :
    pairPattern 1 3+pairPattern p (3*p) ∈ realized (Nat.mul_pos (by decide : 0<3) pp) := by
  let N := 3*p
  let np : 0<N := Nat.mul_pos (by decide) pp
  have d1 : 1∈N.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,np.ne'⟩
  have d3 : 3∈N.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right 3 p,np.ne'⟩
  have dp : p∈N.divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left p 3,np.ne'⟩
  have dN : 3*p∈N.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,np.ne'⟩
  let a (d : ℕ) := pair 1 3 d+pair p (3*p) d
  have weight : ∑ d ∈ N.divisors, a d=0 := by rw [show (∑ d ∈ N.divisors, a d)=_ from Finset.sum_add_distrib, pair_sum d1 d3,pair_sum dp dN,add_zero]
  have db : (3:ℤ)∣1+(p:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [res]
  obtain ⟨b,hb⟩ := db
  have order : (∑ d ∈ N.divisors, (d:ℤ)*(8*a d))=24*(-2*b) := by
    simp only [a,mul_add,Finset.sum_add_distrib]
    rw [weighted_pair d1 d3 (fun d => (d:ℤ)) 8,weighted_pair dp dN (fun d => (d:ℤ)) 8]
    push_cast
    linarith
  have val (z : ℍ) : etaProduct N (fun d => 8*a d) z=(etaQuotient z*etaQuotient (dilatePoint p pp z))^2 := by
    have prod : etaProduct N (fun d => 8*a d) z=etaProduct N (fun d => 8*pair 1 3 d) z*etaProduct N (fun d => 8*pair p (3*p) d) z := by
      simp only [etaProduct,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro d hd
      have nz : eta ((d:ℂ)*z)≠0 := eta_ne_zero (by
        simpa [Complex.mul_im] using mul_pos (show (0:ℝ)<d by exact_mod_cast Nat.pos_of_mem_divisors hd) z.im_pos)
      rw [show 8*a d=8*pair 1 3 d+8*pair p (3*p) d from mul_add ..,zpow_add₀ nz]
    rw [prod,pair_product d1 d3,pair_product dp dN]
    simp [etaQuotient,dilatePoint,mul_pow,← pow_mul,mul_assoc]
  obtain ⟨f,_,unit,ev⟩ := rational_eta_eight np a weight _ order (by
    intro g hg z
    rw [val,val,double_quotient pp res (by simpa only [N,mul_comm p 3] using hg)])
  refine ⟨f,unit,funext fun n => ?_⟩
  cases n with
  | zero => change 0=pairPattern 1 3 0+pairPattern p (3*p) 0; simp [pairPattern,indicator]
  | succ n =>
    change rationalFourierPattern 3 N f _=pairPattern 1 3 (n+1)+pairPattern p (3*p) (n+1)
    rw [ev _ (Nat.succ_pos n)]
    have separate : etaExponent N (fun d => 8*a d) (n+1)=
        etaExponent N (fun d => 8*pair 1 3 d) (n+1)+etaExponent N (fun d => 8*pair p (3*p) d) (n+1) := by
      simp only [etaExponent,a,mul_add,Finset.sum_add_distrib]
    rw [separate,pair_euler d1 d3,pair_euler dp dN]
    simp [pairPattern,indicator,apply_ite Int.cast]

end OggCES.J0.TernaryUnits

