import OggCES.CubicInertPrincipalFactors
import OggCES.DyadicDeterminantEta
import OggCES.TowerRationalStableLine

/-! # Rational descent of the two cubic factors at an inert level prime -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix CongruenceSubgroup CongruenceFourier CubicCharacter DyadicCohomology ModularGroup
open scoped MatrixGroups
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

private theorem gamma_fixed_galois {M : ℕ} (pos : 0 < M) (σ : GalQ) {x : tower}
    (fixed : x∈slashFixed (Gamma0 M)) : towerGalois σ x∈slashFixed (Gamma0 M) := by
  obtain ⟨l,h⟩ := exists_principal_fixed x
  let n : ℕ+ := ⟨M*(l:ℕ),Nat.mul_pos pos l.property⟩
  have atn : x∈principalFixed n := principalFixed_le (dvd_mul_left (l:ℕ) M) h
  intro g hg
  obtain ⟨k,rel⟩ := exists_backward_level_lift n.property (dvd_mul_right M (l:ℕ)) (levelDeterminant n σ) ⟨g,hg⟩
  exact (full_reciprocity_at_level σ rel atn).symm.trans (congrArg (towerGalois σ) (fixed k.val k.property))

private theorem borel_fixed_galois {r M : ℕ} (rp : 0<r) (pos : 0 < M) (σ : GalQ) {k : tower}
    (upper : k∈slashFixed (descentSubgroup M r)) : towerGalois σ k∈slashFixed (descentSubgroup M r) := by
  have h := towerDivide_mem_descent rp (gamma_fixed_galois (Nat.mul_pos rp pos) σ (multiply_fixed rp upper))
  rwa [← galois_divide,towerDivide_multiply] at h

/-- A cube radical in the Borel field whose cube belongs to the lower field
already belongs to the lower field, for every prime r different from three.
The generating translation has r-th power in the Borel. -/
theorem borel_radical_fixed {M r : ℕ} (pr : r.Prime) (away : r≠3) (t : tower) (nt : t≠0)
    (upper : t∈slashFixed (descentSubgroup M r)) (power : t^3∈slashFixed (Gamma0 M)) :
    t∈slashFixed (Gamma0 M) := by
  obtain ⟨χ,law⟩ := multiplier_exists t nt (H:=Gamma0 M) (fun g => power g.val⁻¹ ((Gamma0 M).inv_mem g.property))
  have kills (g : Gamma0 M) (mem : g.val∈descentSubgroup M r) : χ g=1 := by
    apply towerScalar_injective
    apply mul_right_cancel₀ nt
    rw [← law g,map_one,one_mul]
    exact upper g.val⁻¹ ((descentSubgroup M r).inv_mem mem)
  let u := levelTranslation M
  have rot : χ u=1 := by
    have mem : (u^r).val ∈ descentSubgroup M r := by
      refine ⟨(u^r).property,?_⟩
      change (((T^r).val 0 1:ℤ) : ZMod r)=0
      rw [← zpow_natCast,coe_T_zpow]
      simp
    apply (pow_eq_one_iff_of_coprime ((Nat.coprime_primes pr Nat.prime_three).mpr away)).mp
    exact ⟨(map_pow χ u r).symm.trans (kills (u^r) mem),Subtype.ext (χ u).property⟩
  have inside : Gamma0 M ≤ χ.ker.map (Gamma0 M).subtype := by
    conv_lhs => rw [← gamma0_generated_by_translation M r pr]
    rw [Subgroup.closure_le]
    rintro g (rfl|hg)
    · exact ⟨u,rot,rfl⟩
    · exact ⟨⟨g,hg.1⟩,kills _ hg,rfl⟩
  intro g hg
  let h : Gamma0 M := ⟨g⁻¹,(Gamma0 M).inv_mem hg⟩
  obtain ⟨a,ha,eqn⟩ := inside h.property
  have one : χ h=1 := (show a=h from Subtype.ext eqn) ▸ ha
  have value := law h
  rw [one,map_one,one_mul] at value
  change modularSlash (g⁻¹)⁻¹ t=t at value
  simpa only [inv_inv] using value

/-- At every prime r congruent to two modulo three the fixed cubic
factorization descends to rational Fourier coefficients on both fields. -/
theorem rational_cube_factors_at_inert_prime {r M : ℕ} [pr : Fact r.Prime] (inert : r%3=2)
    (pos : 0 < M) (cop : r.Coprime M) (x : tower) (nx : x≠0)
    (upper : x∈slashFixed (descentSubgroup M r)) (rat : ∀ σ : GalQ, towerGalois σ x=x)
    (root : ∃ b : tower, b^3=modularGroupAction T x/x) :
    ∃ v k : tower, v≠0 ∧ k≠0 ∧ x=v*k^3 ∧ v∈slashFixed (Gamma0 M) ∧ k∈slashFixed (descentSubgroup M r) ∧
      (∀ σ : GalQ, towerGalois σ v=v) ∧ (∀ σ : GalQ, towerGalois σ k=k) := by
  obtain ⟨v,k,nv,nk,fac,vf,kf⟩ := tower_cube_factors_at_inert_prime inert pos cop x nx upper root
  have stable (σ : GalQ) : towerGalois σ k/k∈slashFixed (Gamma0 M) := by
    have eqn : (towerGalois σ k/k)^3=v/towerGalois σ v := by
      rw [div_pow]
      apply (div_eq_div_iff (pow_ne_zero _ nk) ((map_ne_zero _).mpr nv)).mpr
      rw [mul_comm ((towerGalois σ) k ^ 3)]
      calc
        _ = towerGalois σ x := by rw [fac,map_mul,map_pow]
        _ = _ := (rat σ).trans fac
    apply borel_radical_fixed pr.out (by omega) _ (div_ne_zero ((map_ne_zero _).mpr nk) nk)
      ((slashFixed _).div_mem (borel_fixed_galois pr.out.pos pos σ kf) kf)
    exact eqn ▸ (slashFixed _).div_mem vf (gamma_fixed_galois pos σ vf)
  have constants (c : algebraicConstants) : (constantGenerator c).value∈slashFixed (Gamma0 M) :=
    fun g _ => constant_mem_levelOne c g trivial
  obtain ⟨y,ny,low,fix⟩ := rational_generator_of_stable_line _ constants k nk stable
  let w := x/y^3
  have shape : w=v/(y/k)^3 := by rw [show w=x/y^3 from rfl,fac,div_pow,div_div_eq_mul_div]
  have yf : y∈slashFixed (descentSubgroup M r) := by
    rw [← div_mul_cancel₀ y nk]
    exact (slashFixed _).mul_mem (fun g hg => low g hg.1) kf
  refine ⟨w,y,div_ne_zero nx (pow_ne_zero _ ny),ny,(div_mul_cancel₀ _ (pow_ne_zero _ ny)).symm,
    shape ▸ (slashFixed _).div_mem vf ((slashFixed _).pow_mem low 3),yf,fun σ => ?_,fix⟩
  change towerGalois σ (x/y^3)=_
  rw [map_div₀,map_pow,rat,fix]

/-- Rational cubic descent at an odd inert prime. -/
theorem inert_rational_cube_factors {r M : ℕ} [pr : Fact r.Prime] (large : 5≤r) (inert : r%3=2)
    (pos : 0 < M) (cop : r.Coprime M) (x : tower) (nx : x≠0)
    (upper : x∈slashFixed (descentSubgroup M r)) (rat : ∀ σ : GalQ, towerGalois σ x=x)
    (root : ∃ b : tower, b^3=modularGroupAction T x/x) :
    ∃ v k : tower, v≠0 ∧ k≠0 ∧ x=v*k^3 ∧ v∈slashFixed (Gamma0 M) ∧ k∈slashFixed (descentSubgroup M r) ∧
      (∀ σ : GalQ, towerGalois σ v=v) ∧ (∀ σ : GalQ, towerGalois σ k=k) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  exact rational_cube_factors_at_inert_prime inert pos cop x nx upper rat root

end OggCES.J0.CubicDescent

