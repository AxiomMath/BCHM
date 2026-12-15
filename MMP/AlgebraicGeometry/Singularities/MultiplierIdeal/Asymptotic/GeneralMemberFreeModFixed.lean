module
public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Singularities.LogResolution.MoriComparison

/-!
# A general member of a system free modulo its fixed divisor

Let `X` be a normal variety over an algebraically closed field `k` of characteristic zero,
`μ : Y ⟶ X` a resolution, `N` a Cartier divisor on `X` and `ψ₁, …, ψ_r ∈ K(X)^×` rational
functions. Suppose that an effective divisor `F` on `Y` lies below every pull-back
`Mᵢ = μ^*(N + div ψᵢ)`, and that the systems `Mᵢ - F` have no common point: every `y ∈ Y` lies off
`Supp (Mᵢ - F)` for some `i`. Then the `μ^*ψᵢ` span a base-point-free linear system in
`H⁰(Y, 𝒪_Y(μ^*N - F))`, and Bertini's theorem gives a general member: there are scalars `cᵢ ∈ k`
with `s = ∑ cᵢ ψᵢ ≠ 0`, `N + div s ≥ 0` and `μ^*(N + div s) = F + H` for a reduced effective
divisor `H` sharing no component with a given reduced snc divisor `G` on `Y` and with `H + G` snc.

## Main results

* `Mori.Divisor.exists_isPullback_eq_add_isSNCDivisor`: the general member `s` and the reduced
  divisor `H`.

## Implementation notes

* Lazarsfeld works on a smooth complex variety `X` with a projective birational `μ` from a smooth
  `Y`. Here `X` is a normal variety over an algebraically closed field of characteristic zero, `μ`
  is a resolution in the sense of `Mori.IsSmoothResolution` (proper, birational, `Y` smooth), and
  `N` is only assumed Cartier: on a smooth `X` every divisor is Cartier.
* The pull-backs `μ^*(N + div ψᵢ)` are given as divisors `M i` on `Y` together with the pull-back
  property `Mori.Divisor.IsPullback`; the pull-back of a Cartier divisor along `μ` exists and is
  unique.
* The rational functions live in `K(X) = Mori.RationalFunctions X`, the scalars `cᵢ ∈ k` enter
  through `k → Γ(X, 𝒪_X) → K(X)`, and `s ≠ 0` is recorded by taking `s` a unit of the field `K(X)`.
* "No component of `H` is a component of `G`" is the disjointness of the supports of `H` and `G` as
  finite sets of prime divisors; reduced and snc divisors are `Intersection.IsReducedEffective` and
  `Intersection.IsSNCDivisor`.
* Effectivity of `N + div s` on `X` is read off the strict transforms of the prime divisors of `X`:
  a proper birational morphism of normal varieties induces an isomorphism of local rings at the
  generic point of a prime divisor of `X` and of its strict transform.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace Divisor

open MMP.Intersection (IsSNCDivisor IsReducedEffective)
open MMP.Fourfold (globalSectionsToRationalFunctions)

private theorem gm_support_sum_single {Y : Scheme.{u}} (S : Finset (PrimeDivisor Y)) :
    (∑ F ∈ S, Finsupp.single F (1 : ℤ)).support = S := by
  classical
  ext F; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

open Classical in
private theorem gm_coeff_sum_single {Y : Scheme.{u}} (S : Finset (PrimeDivisor Y))
    (F : PrimeDivisor Y) :
    DivisorWithCoeffs.coeff (∑ E ∈ S, Finsupp.single E (1 : ℤ) : Divisor Y) F =
      if F ∈ S then 1 else 0 := by
  classical
  change (∑ E ∈ S, Finsupp.single E (1 : ℤ)) F = _
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem gm_sectionToRationalFunctions_smul {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] {M : Divisor Y} (r : Γ(Y, ⊤)) (σ : M.divisorialSubmodule ⊤) :
    sectionToRationalFunctions (r • σ) =
      globalSectionsToRationalFunctions r * sectionToRationalFunctions σ := rfl

private theorem gm_sectionToRationalFunctions_sum_smul {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {M : Divisor Y} {ι : Type*} [Fintype ι]
    (r : ι → Γ(Y, ⊤)) (t : ι → M.divisorialSubmodule ⊤) :
    sectionToRationalFunctions (∑ i, r i • t i) =
      ∑ i, globalSectionsToRationalFunctions (r i) * sectionToRationalFunctions (t i) := by
  let σ : M.divisorialSubmodule ⊤ →+ RationalFunctions Y :=
    { toFun := sectionToRationalFunctions
      map_zero' := map_zero (rationalFunctionsPresheafTopEquiv Y)
      map_add' := fun a b => map_add (rationalFunctionsPresheafTopEquiv Y) a.1 b.1 }
  have hσ := map_sum σ (fun i => r i • t i) Finset.univ
  change sectionToRationalFunctions _ = _ at hσ
  rw [hσ]
  exact Finset.sum_congr rfl fun i _ => gm_sectionToRationalFunctions_smul (r i) (t i)

private theorem gm_coeff_sub_add_ord_nonneg {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {M P F : Divisor Y} {u : (RationalFunctions Y)ˣ}
    (hM : M = P + principalDivisor u) (hF : F ≤ M) (E : PrimeDivisor Y) :
    0 ≤ (P - F).coeff E + E.ord u := by
  have h1 : M.coeff E = P.coeff E + E.ord u := by
    rw [hM, DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
  have h2 : F.coeff E ≤ M.coeff E := hF E
  have h3 : (P - F).coeff E = P.coeff E - F.coeff E := rfl
  omega

private theorem gm_coeff_add_sum_single_nonneg {Y : Scheme.{u}} {F : Divisor Y} (hF : 0 ≤ F)
    (T : Finset (PrimeDivisor Y)) (E : PrimeDivisor Y) :
    0 ≤ (F + ∑ E' ∈ T, Finsupp.single E' (1 : ℤ)).coeff E := by
  rw [DivisorWithCoeffs.coeff_add, gm_coeff_sum_single]
  have := hF E
  split_ifs
  · change 0 ≤ F E + 1
    change 0 ≤ F E at this
    omega
  · change 0 ≤ F E + 0
    change 0 ≤ F E at this
    omega

private theorem gm_pullbackRat_global {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (r : Γ(X, ⊤)) :
    pullbackRat f (globalSectionsToRationalFunctions r) =
      globalSectionsToRationalFunctions (f.appTop r) := pullbackRat_germ f r

private theorem gm_scalars_comp {k : Type u} [Field k] {X Y : Scheme.{u}} (f : Y ⟶ X)
    (sX : X ⟶ Spec (.of k)) (c : k) :
    f.appTop (scalarsToGlobalSections k sX c) = scalarsToGlobalSections k (f ≫ sX) c := rfl

private theorem gm_isUnit_of_ne_zero {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {s : RationalFunctions X} (hs : s ≠ 0) : IsUnit s := by
  have e := rationalFunctionsEquivFunctionField X
  have h : e s ≠ 0 := (map_ne_zero_iff e e.injective).mpr hs
  simpa using (isUnit_iff_ne_zero.mpr h).map e.symm

/-- On a smooth variety, a divisor satisfying `Intersection.IsSNCDivisor` (simple normal crossings
at the closed points) satisfies `Mori.DivisorWithCoeffs.IsSNC` (simple normal crossings at every
point). -/
private theorem gm_isSNC_of_isSNCDivisor {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [CompactSpace Y]
    (hY : AlgebraicGeometry.IsVariety k sY) (hsm : IsSmoothScheme sY) {G : Divisor Y}
    (hG : IsSNCDivisor sY G) : DivisorWithCoeffs.IsSNC sY G :=
  MMP.Flips.IsSNCDivisor.isSNC hY hsm ⟨hG.1, hG.2.1, fun x hx => by
    obtain ⟨n, w, σ, hw, hσ, hI⟩ := hG.exists_isRegularSystemOfParameters x hx
    exact ⟨n, w, σ, hw, hσ, hI⟩⟩

/-- A general linear combination of finitely many sections, one of them nonzero, is nonzero: the
coefficient vectors `c` with `∑ cᵢ sᵢ = 0` form a proper subspace of `kⁱ`, contained in the kernel
of a linear form `ℓ` with `ℓ(e_j) ≠ 0`. -/
private theorem gm_exists_polynomial_sum_smul_ne_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X]
    {H : Divisor X} {ι : Type*} [Fintype ι] (s : ι → H.divisorialSubmodule ⊤) (j : ι)
    (hj : s j ≠ 0) :
    ∃ Q : MvPolynomial ι k, Q ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c Q ≠ 0 →
      (∑ i, scalarsToGlobalSections k sX (c i) • s i) ≠ 0 := by
  classical
  let p : Submodule k (ι → k) :=
    { carrier := {c | ∑ i, scalarsToGlobalSections k sX (c i) • s i = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_smul,
          Finset.sum_add_distrib] at *
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro a c hc
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul] at *
        rw [← Finset.smul_sum, hc, smul_zero] }
  have hjp : (Pi.single j 1 : ι → k) ∉ p := by
    intro h
    apply hj
    have : ∑ i, scalarsToGlobalSections k sX ((Pi.single j 1 : ι → k) i) • s i = 0 := h
    rwa [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp),
      Pi.single_eq_same, map_one, one_smul] at this
  obtain ⟨ℓ, hℓ, hp⟩ := Submodule.exists_le_ker_of_notMem hjp
  let Q : MvPolynomial ι k :=
    ∑ i, MvPolynomial.C (ℓ (fun j => if i = j then 1 else 0)) * MvPolynomial.X i
  have heval : ∀ c, MvPolynomial.eval c Q = ℓ c := by
    intro c
    rw [LinearMap.pi_apply_eq_sum_univ ℓ c]
    simp [Q, mul_comm]
  exact ⟨Q, fun h => hℓ (by rw [← heval, h, map_zero]),
    fun c hc h0 => hc ((heval c).trans (LinearMap.mem_ker.mp (hp h0)))⟩

open Classical in
/-- Bertini on a smooth variety `Y`, for a free system of sections of a Cartier divisor `D` and a
reduced snc divisor `∑_{E ∈ S} E`: some coefficient vector gives a nonzero member whose divisor of
zeros is a reduced divisor `∑_{E ∈ T} E` disjoint from `S` with `∑_{E ∈ T ∪ S} E` snc. -/
private theorem gm_exists_general_member {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsSmoothVariety k sY] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] (D : Divisor Y) (hD : D.IsCartier) {ι : Type*} [Fintype ι]
    (t : ι → D.divisorialSubmodule ⊤)
    (ht : ∀ y : Y, ∃ (i : ι) (hi : t i ≠ 0), y ∉ (D.zeroDivisor (t i) hi).supp)
    (S : Finset (PrimeDivisor Y))
    (hS : DivisorWithCoeffs.IsSNC sY (∑ E ∈ S, Finsupp.single E (1 : ℤ))) :
    ∃ (c : ι → k) (hτ : (∑ i, scalarsToGlobalSections k sY (c i) • t i) ≠ 0)
      (T : Finset (PrimeDivisor Y)),
      D.zeroDivisor _ hτ = ∑ E ∈ T, Finsupp.single E (1 : ℤ) ∧ Disjoint T S ∧
        DivisorWithCoeffs.IsSNC sY (∑ E ∈ T ∪ S, Finsupp.single E (1 : ℤ)) := by
  classical
  letI : Y.Over (Spec (.of k)) := ⟨sY⟩
  have : IsSmoothVariety k (Y ↘ Spec (.of k)) := ‹IsSmoothVariety k sY›
  obtain ⟨i₀, hi₀, -⟩ := ht (Nonempty.some inferInstance)
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := gm_exists_polynomial_sum_smul_ne_zero sY t i₀ hi₀
  obtain ⟨Q₂, hQ₂, hQ₂'⟩ :=
    MMP.Mori.exists_polynomial_zeroDivisor_eq_sum_isSNC (k := k) (Y := Y) D hD t ht S hS
  have : Infinite k := inferInstance
  obtain ⟨c, hc⟩ : ∃ c : ι → k, MvPolynomial.eval c (Q₁ * Q₂) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hQ₁ hQ₂ (MvPolynomial.funext fun c => by rw [h c, map_zero])
  rw [map_mul] at hc
  have hτ := hQ₁' c (left_ne_zero_of_mul hc)
  obtain ⟨T, hT, hTS, hsnc, -⟩ := hQ₂' c (right_ne_zero_of_mul hc) hτ
  exact ⟨c, hτ, T, hT, hTS, hsnc⟩

open Classical in
private theorem gm_isSNCDivisor_sum_single_add {Y Z : Scheme.{u}} {f : Y ⟶ Z}
    [IsLocallyNoetherian Y] {G : Divisor Y} {T : Finset (PrimeDivisor Y)}
    (hG : IsSNCDivisor f G) (hTS : Disjoint T G.support)
    (hTsnc : DivisorWithCoeffs.IsSNC f (∑ E ∈ T ∪ G.support, Finsupp.single E (1 : ℤ))) :
    IsSNCDivisor f (∑ E ∈ T, Finsupp.single E (1 : ℤ) + G) := by
  refine hTsnc.isSNCDivisor_of_support_subset ?_ ?_
  · intro E
    rw [DivisorWithCoeffs.coeff_add, gm_coeff_sum_single]
    by_cases hE : E ∈ T
    · have hG0 : G.coeff E = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hTS hE)
      rw [if_pos hE, hG0]
      exact Or.inr (by simp)
    · rw [if_neg hE]
      rcases hG.1 E with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
  · refine Finsupp.support_add.trans ?_
    rw [gm_support_sum_single, gm_support_sum_single]

private theorem gm_nonneg_of_isPullback {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y] [CompactSpace Y]
    (hX : AlgebraicGeometry.IsVariety k sX) {μ : Y ⟶ X} (hμ : IsSmoothResolution sX μ)
    [IsDominant μ] [IsProper μ] (hsm : IsSmoothVariety k (μ ≫ sX))
    {D : Divisor X} (hD : D.IsCartier) {B : Divisor Y}
    (hDB : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ D.supp)
    (hpb : D.IsPullback μ hDB B) (hB : ∀ E, 0 ≤ B.coeff E) : 0 ≤ D := by
  have := hX
  intro P'
  obtain ⟨E, heq, hiso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} (k := k)
      (sY := sX) ⟨hX, inferInstance⟩ (f := μ) ⟨hsm.toIsVariety, inferInstance⟩
      hμ.isBirationalMorphism P'
  haveI := hiso
  have h1 := MMP.Positivity.coeff_eq_of_isPullback E P' heq hD hpb
  change 0 ≤ D.coeff P'
  rw [← h1]
  exact hB E

private theorem gm_exists_sections {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {ι : Type*} {P F : Divisor Y} (u : ι → (RationalFunctions Y)ˣ)
    (M : ι → Divisor Y) (hMi : ∀ i, M i = P + principalDivisor (u i)) (hFM : ∀ i, F ≤ M i)
    (hfree : ∀ y : Y, ∃ i, y ∉ (M i - F).supp) :
    ∃ t : ι → (P - F).divisorialSubmodule ⊤,
      (∀ i, sectionToRationalFunctions (t i) = (u i : RationalFunctions Y)) ∧
      ∀ y : Y, ∃ (i : ι) (hi : t i ≠ 0), y ∉ ((P - F).zeroDivisor (t i) hi).supp := by
  let t : ι → (P - F).divisorialSubmodule ⊤ := fun i =>
    ⟨fun Z => (u i : RationalFunctions Y) Z.1,
      MMP.Fourfold.isDivisorialSection_of_unit (u i)
        (fun E _ => gm_coeff_sub_add_ord_nonneg (hMi i) (hFM i) E)⟩
  have hsec : ∀ i, sectionToRationalFunctions (t i) = (u i : RationalFunctions Y) :=
    fun i => rfl
  have h00 : sectionToRationalFunctions (0 : (P - F).divisorialSubmodule ⊤) = 0 :=
    map_zero (rationalFunctionsPresheafTopEquiv Y)
  have hti : ∀ i, t i ≠ 0 := by
    intro i h0
    obtain ⟨y⟩ : Nonempty Y := inferInstance
    have hu' := (Pi.isUnit_iff.mp (u i).isUnit) (pointComponent y)
    rw [← hsec i, h0, h00] at hu'
    exact not_isUnit_zero hu'
  have hzero : ∀ i, (P - F).zeroDivisor (t i) (hti i) = M i - F := by
    intro i
    have hu : (isUnit_sectionToRationalFunctions (hti i)).unit = u i := Units.ext (hsec i)
    rw [zeroDivisor_eq, hu, hMi i]
    abel
  refine ⟨t, hsec, fun y => ?_⟩
  obtain ⟨i, hi⟩ := hfree y
  exact ⟨i, hti i, by rwa [hzero]⟩

private theorem gm_pullbackRat_sum_smul {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (μ : Y ⟶ X)
    [IsDominant μ] {ι : Type*} [Fintype ι] {D : Divisor Y} (ψ : ι → (RationalFunctions X)ˣ)
    (hψB : ∀ (i : ι) (Z : irreducibleComponents Y),
      μ (componentGenericPoint Y Z) ∉ (principalDivisor (ψ i)).supp)
    (t : ι → D.divisorialSubmodule ⊤)
    (hsec : ∀ i, sectionToRationalFunctions (t i) =
      (pullbackRationalFunction μ (ψ i) (hψB i) : RationalFunctions Y))
    (c : ι → k) :
    pullbackRat μ (∑ i, globalSectionsToRationalFunctions (scalarsToGlobalSections k sX (c i)) *
        (ψ i : RationalFunctions X)) =
      sectionToRationalFunctions (∑ i, scalarsToGlobalSections k (μ ≫ sX) (c i) • t i) := by
  rw [gm_sectionToRationalFunctions_sum_smul
    (fun i => scalarsToGlobalSections k (μ ≫ sX) (c i)) t, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, gm_pullbackRat_global, gm_scalars_comp, hsec]
  congr 1
  exact (coe_pullbackRationalFunction μ (ψ i) (hψB i)).symm

/-- **A general member of a system free modulo its fixed divisor** (Lazarsfeld §11.1). Let
`μ : Y ⟶ X` be a resolution of a normal variety over an algebraically closed field of
characteristic zero, `N` a Cartier divisor on `X`, `ψᵢ` finitely many units of `K(X)` with
pull-backs `M i = μ^*(N + div ψᵢ)`, `F` an effective divisor on `Y` with `F ≤ M i` for all `i`
such that every point of `Y` lies off `Supp (M i - F)` for some `i`, and `G` a reduced snc
divisor on `Y`. Then some `s = ∑ cᵢ ψᵢ ≠ 0` (`cᵢ ∈ k`) has `N + div s ≥ 0` and
`μ^*(N + div s) = F + H` with `H` reduced effective, sharing no component with `G`, and `H + G`
snc. -/
@[mmp "lem_ami_asymptotic_directed_general_member"]
public theorem exists_isPullback_eq_add_isSNCDivisor
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsVariety k sX) {μ : Y ⟶ X} (hμ : IsSmoothResolution sX μ)
    {N : Divisor X} (hN : N.IsCartier) {ι : Type*} [Fintype ι]
    (ψ : ι → (RationalFunctions X)ˣ) (M : ι → Divisor Y)
    (hM : ∀ i, ∃ hB, (N + principalDivisor (ψ i)).IsPullback μ hB (M i))
    {F : Divisor Y} (hF : 0 ≤ F) (hFM : ∀ i, F ≤ M i)
    (hfree : ∀ y : Y, ∃ i, y ∉ (M i - F).supp)
    {G : Divisor Y} (hG : IsSNCDivisor (μ ≫ sX) G) :
    ∃ (c : ι → k) (s : (RationalFunctions X)ˣ),
      (s : RationalFunctions X) =
        ∑ i, globalSectionsToRationalFunctions (scalarsToGlobalSections k sX (c i)) *
          (ψ i : RationalFunctions X) ∧
      0 ≤ N + principalDivisor s ∧
      ∃ H : Divisor Y, IsReducedEffective H ∧
        (∃ hB, (N + principalDivisor s).IsPullback μ hB (F + H)) ∧
        Disjoint H.support G.support ∧ IsSNCDivisor (μ ≫ sX) (H + G) := by
  classical
  have : IsIntegral Y := hμ.isIntegral
  have : IsDominant μ := hμ.isBirationalMorphism.isDominant
  have : IsProper μ := hμ.isProper
  have := hX
  have hsm : IsSmoothVariety k (μ ≫ sX) :=
    { toIsVariety := by constructor <;> infer_instance
      toSmooth := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
        rw [← smoothLocus_eq_smoothLocus]
        exact hμ.isSmoothScheme) }
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace μ
  have hBN : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ N.supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ _ Z
  obtain ⟨P, hP⟩ := hN.exists_isPullback hBN
  have hPc : P.IsCartier := MMP.Fourfold.isCartier_of_isPullback μ hN hP
  have hFc : F.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hμ.isSmoothScheme F
  have hAc : (P - F).IsCartier := hPc.sub hFc
  have hψB : ∀ (i : ι) (Z : irreducibleComponents Y),
      μ (componentGenericPoint Y Z) ∉ (principalDivisor (ψ i)).supp :=
    fun i Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ _ Z
  let u : ι → (RationalFunctions Y)ˣ := fun i => pullbackRationalFunction μ (ψ i) (hψB i)
  have hMi : ∀ i, M i = P + principalDivisor (u i) := by
    intro i
    obtain ⟨hB, hMi⟩ := hM i
    have hadd := IsPullback.add hN (isCartier_principalDivisor (ψ i)) hB hP
      (isPullback_principalDivisor (ψ i) (hψB i))
    exact hMi.eq (hN.add (isCartier_principalDivisor _)) hadd
  obtain ⟨t, hsec, ht⟩ := gm_exists_sections u M hMi hFM hfree
  have h00 : sectionToRationalFunctions (0 : (P - F).divisorialSubmodule ⊤) = 0 :=
    map_zero (rationalFunctionsPresheafTopEquiv Y)
  have hGsnc : DivisorWithCoeffs.IsSNC (μ ≫ sX) G :=
    gm_isSNC_of_isSNCDivisor hsm.toIsVariety hμ.isSmoothScheme hG
  have hS : DivisorWithCoeffs.IsSNC (μ ≫ sX) (∑ E ∈ G.support, Finsupp.single E (1 : ℤ)) :=
    hGsnc.of_support_subset (by rw [gm_support_sum_single])
  obtain ⟨c, hτ, T, hT, hTS, hTsnc⟩ :=
    gm_exists_general_member (sY := μ ≫ sX) (P - F) hAc t ht G.support hS
  set s : RationalFunctions X :=
    ∑ i, globalSectionsToRationalFunctions (scalarsToGlobalSections k sX (c i)) *
      (ψ i : RationalFunctions X)
  have hpbs : pullbackRat μ s = sectionToRationalFunctions
      (∑ i, scalarsToGlobalSections k (μ ≫ sX) (c i) • t i) :=
    gm_pullbackRat_sum_smul (sX := sX) μ ψ hψB t hsec c
  have hs0 : s ≠ 0 := by
    intro h0
    apply hτ
    apply sectionToRationalFunctions_injective
    rw [← hpbs, h0, map_zero, h00]
  have hsunit : IsUnit s := gm_isUnit_of_ne_zero hs0
  have hsU : ∀ Z : irreducibleComponents Y,
      μ (componentGenericPoint Y Z) ∉ (principalDivisor hsunit.unit).supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ _ Z
  have hτunit : (isUnit_sectionToRationalFunctions hτ).unit =
      pullbackRationalFunction μ hsunit.unit hsU := by
    refine Units.ext ?_
    rw [IsUnit.unit_spec, coe_pullbackRationalFunction μ hsunit.unit hsU, hsunit.unit_spec,
      hpbs]
  have hFH : F + ∑ E ∈ T, Finsupp.single E (1 : ℤ) =
      P + principalDivisor (pullbackRationalFunction μ hsunit.unit hsU) := by
    rw [← hT, zeroDivisor_eq, hτunit]
    abel
  have hBs : ∀ Z : irreducibleComponents Y,
      μ (componentGenericPoint Y Z) ∉ (N + principalDivisor hsunit.unit).supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ _ Z
  have hpb : (N + principalDivisor hsunit.unit).IsPullback μ hBs
      (F + ∑ E ∈ T, Finsupp.single E (1 : ℤ)) := by
    rw [hFH]
    exact IsPullback.add hN (isCartier_principalDivisor _) hBs hP
      (isPullback_principalDivisor hsunit.unit hsU)
  refine ⟨c, hsunit.unit, hsunit.unit_spec,
    gm_nonneg_of_isPullback hX hμ hsm (D := N + principalDivisor hsunit.unit)
      (hN.add (isCartier_principalDivisor _)) hBs hpb (gm_coeff_add_sum_single_nonneg hF T),
    ∑ E ∈ T, Finsupp.single E (1 : ℤ), ?_, ⟨hBs, hpb⟩, ?_,
    gm_isSNCDivisor_sum_single_add hG hTS hTsnc⟩
  · intro E
    rw [gm_coeff_sum_single]
    split_ifs <;> simp
  · rwa [gm_support_sum_single]

end Divisor

end MMP.Mori
