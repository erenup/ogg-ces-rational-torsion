module

public import OggCES.CDTIharaCongruence
public import Mathlib.RingTheory.Coprime.Lemmas

/-! Elementary generation of SL₂(ℤ[1/p]) by adjacent integral vertices. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Ihara
open Matrix ModularGroup
open scoped MatrixGroups

private def U {R : Type*} [CommRing R] (x : R) : SL(2,R) := ⟨!![1,x;0,1],by simp⟩
private def L {R : Type*} [CommRing R] (x : R) : SL(2,R) := ⟨!![1,0;x,1],by simp⟩
private def W (R : Type*) [CommRing R] : SL(2,R) := ⟨!![0,(-1:R);1,0],by simp⟩
private def D {R : Type*} [CommRing R] (u : Rˣ) : SL(2,R) := ⟨!![↑u⁻¹,0;0,(u:R)], by simp⟩

private theorem shift {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    D u * U ((u:R)^2 * x) = U x * D u := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change (!![↑u⁻¹,0;0,(u:R)] * !![1,(u:R)^2*x;0,1]) i j =
    (!![1,x;0,1] * !![↑u⁻¹,0;0,(u:R)]) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,pow_two,← mul_assoc,mul_comm x]

private theorem all_upper (p : ℕ) (A : Subgroup SL(2,localized p))
    (hZ : ∀ z : ℤ, U (z : localized p) ∈ A) (hD : D (localPrime p) ∈ A)
    (x : localized p) : U x ∈ A := by
  let u := localPrime p
  have hu : (u:localized p) = (p:localized p) := by simp [u,localPrime]
  have step (y : localized p) (hy : U ((u:localized p)^2*y) ∈ A) : U y ∈ A := by
    exact (A.mul_mem_cancel_right hD).mp (shift u y ▸ A.mul_mem hD hy)
  have many (n : ℕ) (y : localized p) (hy : U (((u:localized p)^2)^n * y) ∈ A) : U y ∈ A := by
    induction n generalizing y with
    | zero => simpa using hy
    | succ n ih =>
      apply step
      apply ih
      simpa only [pow_succ,mul_assoc] using hy
  obtain ⟨⟨z,⟨v,n,rfl⟩⟩,hv⟩ := IsLocalization.surj (Submonoid.powers (p:ℤ)) x
  have h : x * (p:localized p)^n = (z : localized p) := by simpa using hv
  apply many n
  have eqn : ((u:localized p)^2)^n*x = ((z * (p:ℤ)^n:ℤ):localized p) := by
    rw [hu,Int.cast_mul,Int.cast_pow,Int.cast_natCast,← h,← pow_mul, mul_comm 2 n,pow_mul,pow_two]
    ring
  rw [eqn]
  apply hZ

private theorem upper_cell {R : Type*} [CommRing R] (A : Subgroup SL(2,R))
    (hu : ∀ x, U x ∈ A) (hw : W R ∈ A) (g : SL(2,R)) (hc : g 1 0 = 0) : g ∈ A := by
  have hl (x : R) : L x ∈ A := by
    have rel : W R * U (-x) = L x * W R := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change (!![0,(-1:R);1,0] * !![1,-x;0,1]) i j = (!![1,0;x,1] * !![0,(-1:R);1,0]) i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    exact (A.mul_mem_cancel_right hw).mp (rel ▸ A.mul_mem hw (hu _))
  let a := g 0 0
  let d := g 1 1
  let b := g 0 1
  have hd : a*d = 1 := by simpa [a,d,det_fin_two,hc,-Matrix.SpecialLinearGroup.det_coe] using g.property
  have fac : U a * L (-d) * U a * W R * U (d*b) = g := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (!![1,a;0,1]*!![1,0;-d,1]*!![1,a;0,1]*!![0,(-1:R);1,0]*!![1,d*b;0,1]) i j = _
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc, a,b,d] <;>
      dsimp [a,d] at hd <;> grind
  exact fac ▸ A.mul_mem (A.mul_mem (A.mul_mem (A.mul_mem (hu _) (hl _)) (hu _)) hw) (hu _)

private theorem triangularize (p : ℕ) (g : SL(2,localized p)) :
    ∃ h : SL(2,ℤ), (fullVertex p false h * g) 1 0 = 0 := by
  obtain ⟨a,b,s,ha,hb⟩ := IsLocalization.surj₂ (Submonoid.powers (p:ℤ)) (localized p) (g 0 0) (g 1 0)
  let j := algebraMap ℤ (localized p)
  have unit : IsUnit (j s.val) := IsLocalization.map_units (localized p) s
  by_cases z : b = 0
  · refine ⟨1, ?_⟩
    simp only [map_one,one_mul]
    apply unit.mul_left_injective
    simpa [z] using hb
  obtain ⟨t,a',b',_, hprim, ha',hb'⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a z)
  obtain ⟨k,ka,kb⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hprim).exists_SL2_col 0
  refine ⟨k⁻¹, ?_⟩
  change (((k⁻¹).val.map (Int.castRingHom (localized p))) * g.val) 1 0 = 0
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.map_apply]
  change ((-(k 1 0):ℤ):localized p)*g 0 0 + (k 0 0:localized p)*g 1 0 = 0
  apply unit.mul_left_injective
  change (((-(k 1 0):ℤ):localized p)*g 0 0 + (k 0 0:localized p)*g 1 0) * (algebraMap ℤ (localized p)) s.val = 0 * (algebraMap ℤ (localized p)) s.val
  rw [Int.cast_neg,ka,kb,add_mul,mul_assoc,mul_assoc,ha,hb,ha',hb',zero_mul]
  simp
  ring

/-- The two full integral vertices generate all of SL₂(ℤ[1/p]). -/
theorem full_vertices_generate (p : ℕ) :
    (fullVertex p false).range ⊔ (fullVertex p true).range = ⊤ := by
  let A := (fullVertex p false).range ⊔ (fullVertex p true).range
  have l (g : SL(2,ℤ)) : fullVertex p false g ∈ A :=
    (le_sup_left : (fullVertex p false).range ≤ A) ⟨g,rfl⟩
  have r (g : SL(2,ℤ)) : fullVertex p true g ∈ A :=
    (le_sup_right : (fullVertex p true).range ≤ A) ⟨g,rfl⟩
  have hw : W (localized p) ∈ A := by
    have eqn : fullVertex p false S = W (localized p) := by
      apply Matrix.SpecialLinearGroup.ext
      intro i k
      change (S i k : localized p) = _
      rw [coe_S]
      fin_cases i <;> fin_cases k <;> simp [W]
    exact eqn ▸ l S
  have hD : D (localPrime p) ∈ A := by
    have eqn : D (localPrime p) * W (localized p) = fullVertex p true S := by
      apply Matrix.SpecialLinearGroup.ext
      intro i k
      let u := localPrime p
      change (!![(↑u⁻¹:localized p),0;0,(u:localized p)] * !![0,(-1:localized p);1,0]) i k =
        !![(S 0 0:localized p), ↑u⁻¹*(S 0 1:localized p); (u:localized p)*(S 1 0:localized p), (S 1 1:localized p)] i k
      rw [coe_S]
      fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    exact (A.mul_mem_cancel_right hw).mp (eqn ▸ r S)
  have hu (x : localized p) : U x ∈ A := by
    apply all_upper p A _ hD
    intro z
    have eqn : fullVertex p false (T^z) = U (z:localized p) := by
      apply Matrix.SpecialLinearGroup.ext
      intro i k
      change ((T^z) i k : localized p) = _
      rw [coe_T_zpow]
      fin_cases i <;> fin_cases k <;> simp [U]
    exact eqn ▸ l _
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨h,hh⟩ := triangularize p g
  exact (A.mul_mem_cancel_left (l h)).mp (upper_cell A hu hw _ hh)

/-- The image of the edge amalgam is exactly the full principal congruence
subgroup of SL₂(ℤ[1/p]). -/
theorem arithmetic_range_eq_ker {N p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N) :
    (arithmeticRealization N p (Fact.out : p.Prime).ne_zero).range =
      (arithmeticReduction ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)).ker := by
  rw [arithmetic_principal_kernel hp,full_vertices_generate,top_inf_eq]

end OggCES.CDT.Ihara
