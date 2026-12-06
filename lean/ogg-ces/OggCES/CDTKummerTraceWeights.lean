import OggCES.CDTOddRadicalWeights
import OggCES.CDTAnalyticDegree

/-! A complex vector space of forms with elementary abelian principal
monodromy. Finite sums of conjugate radicals can thus enter the rational
Fourier degree estimate without being radicals themselves. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence UpperHalfPlane ModularForm CongruenceSubgroup
  PowerSeries Function Filter
open scoped MatrixGroups Topology Manifold
set_option maxHeartbeats 2000000

def abelianMonodromy (ℓ : ℕ) : Submodule ℂ (ℍ→ℂ) where
  carrier := {f | ∃ n : ℕ, 0<n ∧ PrincipalActions n ℓ f}
  zero_mem' := ⟨1,one_pos,fun _ _ _ ↦ rfl,fun _ _ _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro f u ⟨n,hn,af⟩ ⟨m,hm,au⟩
    exact ⟨n*m,Nat.mul_pos hn hm,(af.weaken (dvd_mul_right n m)).binary (au.weaken (dvd_mul_left m n)) (·+·)⟩
  smul_mem' := by
    rintro c f ⟨n,hn,af⟩
    exact ⟨n,hn,af.comp (c*·)⟩

theorem abelianMonodromy_of_radical {ℓ : ℕ} (hl : 0<ℓ) {f : ℍ→ℂ} (hol : MDiff f)
    (inv : f^ℓ∈congruence 0) : f∈abelianMonodromy ℓ := by
  obtain ⟨n,hn,fix⟩ := inv
  have scalar (g : SL(2,ℤ)) (hg : g∈Gamma n) : ∃ c : ℂ, c^ℓ=1 ∧ ∀ z : ℍ, f (g • z)=c*f z := by
    let F := f ∘ ofComplex
    have nf : MeromorphicNFOn F {z | 0<z.im} := fun _ h ↦
      ((UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds h)).meromorphicNFAt
    obtain ⟨c,hc,e⟩ := meromorphicRoot_transform_scalar (f:=F^ℓ) hl nf (fun _ ↦ EventuallyEq.rfl) g
      (fun z ↦ by simpa [F,SL_slash_apply] using congrFun (fix g hg) z)
    exact ⟨c,hc,fun z ↦ by simpa [F] using e z⟩
  refine ⟨n,hn,?_,?_⟩
  · intro g hg
    obtain ⟨c,hc,trans⟩ := scalar g hg
    have iter (k : ℕ) (z : ℍ) : f (g^k • z)=c^k*f z := by
      induction k generalizing z with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_succ,mul_smul,ih,trans,mul_assoc]
    intro z
    rw [iter,hc,one_mul]
  · intro g hg h hh z
    obtain ⟨c,_,cg⟩ := scalar g hg
    obtain ⟨d,_,ch⟩ := scalar h hh
    let w := g⁻¹ • (h⁻¹ • z)
    have eqn : f (g • (h • w))=f (h • (g • w)) := by rw [cg,ch,ch,cg]; ring
    simpa only [w,mul_smul,smul_inv_smul] using eqn

def monodromyAtWeight (ℓ : ℕ) (t : ℤ) : Submodule ℂ (ℍ→ℂ) :=
  Submodule.comap (show (ℍ→ℂ) →ₗ[ℂ] (ℍ→ℂ) from
    { toFun := fun f ↦ f * EtaWeight.factor (12*(-t))
      map_add' := fun f g ↦ add_mul f g _
      map_smul' := fun c f ↦ by ext; simp [mul_assoc] }) (abelianMonodromy ℓ)

theorem monodromyAtWeight_of_radical {ℓ : ℕ} (hl : 0<ℓ) {t : ℤ} {f : ℍ→ℂ} (hol : MDiff f)
    (rad : f^ℓ∈congruence ((ℓ:ℤ)*(12*t))) : f∈monodromyAtWeight ℓ t := by
  change f*EtaWeight.factor (12*(-t))∈abelianMonodromy ℓ
  apply abelianMonodromy_of_radical hl (hol.mul (EtaWeight.holomorphic _))
  rw [mul_pow]
  have fixed := mul_congruence rad (power_congruence (eta_multiple_twelve (-t)) ℓ)
  simpa only [show (ℓ:ℤ)*(12*t)+(ℓ:ℤ)*(12*(-t))=0 by ring] using fixed

theorem congruence_of_monodromyAtWeight {ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (ihara : RadicalIhara ℓ)
    (t : ℤ) {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {w : SL(2,ℤ)→ℕ} (hw : ∀g,0<w g)
    {f : ℍ→ℂ} (hf : f∈weakForms Γ (12*t) w) {h : ℕ} (hh : 0<h)
    (a : ℕ→ℤ) (ex : Expansion h (fun i ↦ (a i:ℂ)) f) (allow : f∈monodromyAtWeight ℓ t) :
    f∈congruence (12*t) := by
  let D := EtaWeight.factor (12*(-t))
  obtain ⟨H,v,hH,hv,form⟩ := EtaWeight.weak (12*(-t))
  let := fi
  let := hH
  have weight : 12*t+12*(-t)=0 := by ring
  have prod : f*D∈weakForms (Γ⊓H) 0 (fun g ↦ w g*v g) := weight ▸ EtaWeight.weak_mul hw hv hf form
  let b := fun i ↦ (EtaWeight.atWidth (12*(-t)) h hh).coeff i
  have ed : Expansion h (fun i ↦ (b i:ℂ)) D := EtaWeight.expansion _ h hh
  have both := RationalTranslation.expansion_mul (Int.castRingHom ℂ) a b ex ed
  obtain ⟨n,hn,act⟩ := allow
  let N := cuspWidth (Γ⊓H)*h*n
  let sz := Nat.mul_pos (Nat.mul_pos (width_pos (Γ⊓H)) hh) hn
  let P := PowerSeries.mk (fun n ↦ ∑ e ∈ Finset.HasAntidiagonal.antidiagonal n, a e.1*b e.2)
  let A : BoundedForm (2*N) := {
    group := Γ⊓H,finite := inferInstance,width := (dvd_mul_right _ _).trans ((dvd_mul_right _ n).trans (dvd_mul_left _ 2))
    cusp := fun g ↦ w g*v g, positive := fun g ↦ Nat.mul_pos (hw g) (hv g), f := f*D,modular := prod
    h := ⟨h,hh⟩,d := 1,b := 0,series := P
    divides := (dvd_mul_left _ _).trans ((dvd_mul_right _ n).trans (dvd_mul_left _ 2))
    sums := fun z ↦ by
      simp only [PNat.val_ofNat,Nat.cast_one,neg_zero,zpow_zero,one_mul]
      convert both z using 2
      simp only [P,PowerSeries.coeff_mk,Int.coe_castRingHom]
      rfl }
  have aa : PrincipalActions (2*N) ℓ A.f := act.weaken ((dvd_mul_left _ _).trans (dvd_mul_left N 2))
  obtain ⟨fin,ub⟩ := weak_relative_degree_bound
  have cong := congruence_of_principal_actions_degree_bounds large sz fin ub ihara A aa
  obtain ⟨m,hm,fix⟩ := cong
  refine ⟨m*2,Nat.mul_pos hm (by decide),fun g hg ↦ ?_⟩
  have e : (f*D) ∣[12*t+12*(-t)] g = f*D := weight.symm ▸ fix g (gamma_anti (dvd_mul_right _ _) hg)
  rw [mul_slash_SL2,eta_multiple_twelve_fixed (-t) g (gamma_anti (dvd_mul_left _ _) hg)] at e
  funext z
  exact mul_right_cancel₀ (EtaWeight.nonzero _ z) (congrFun e z)

end OggCES.CDT.WeakFields
