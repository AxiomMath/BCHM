module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RationalLinearSystemOver
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.CommonDenominator
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.RoundDownComparison
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.GeneralMemberFreeModFixed
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.PrincipalizeBaseIdeal
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PullbackCoeffLinear
public import MMP.AlgebraicGeometry.Singularities.LogResolution.SncCriterion
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalenceOverPoint
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.WellDefined
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Positivity.RelativeEffectiveAdjoint
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres
public import MMP.AlgebraicGeometry.Singularities.LogResolution.MoriComparison
public import MMP.AlgebraicGeometry.Dimension.LocallyOfFiniteType
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorImage
public import MMP.AlgebraicGeometry.Divisor.RegularWeilCartier
import all MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.IndependentOfResolution
import all MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.RoundDownComparison
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimension

/-!
# Finitely many representatives of `|L|_ℚ` are dominated by one

Let `X` be a smooth variety over an algebraically closed field `k` of characteristic zero, `L` an
`ℝ`-divisor on `X` and `D₁, …, D_r ∈ 𝔈(L) = |L|_ℚ`, `r ≥ 1`, effective `ℝ`-divisors
`ℚ`-linearly equivalent to `L`. There is `D ∈ 𝔈(L)` whose multiplier ideal contains every
`𝒥(X, Dᵢ)`. In particular the multiplier ideals `𝒥(X, D)`, `D ∈ 𝔈(L)`, form a directed family.

Clearing denominators gives `p ≥ 2` and rational functions `ψᵢ` with `p(Dᵢ - D₁) = div ψᵢ`;
for a general member `s` of the span of the `ψᵢ` in `H⁰(X, 𝒪_X(⌊pD₁⌋))`, taken on a log
resolution principalizing its base ideal (Bertini), the divisor `D = D₁ + div(s)/p` has
`⌊μ^*D⌋ ≤ ⌊μ^*Dᵢ⌋` for every `i`.

## Main results

* `Mori.RDivisor.exists_mem_rationalLinearSystemOver_isMultiplierIdeal_subset`: some `D ∈ 𝔈(L)` has
  `𝒥(X, Dᵢ) ⊆ 𝒥(X, D)` for all `i`.

## Implementation notes

* `𝔈(L)` is `Mori.RDivisor.rationalLinearSystemOver sX L` for the structure morphism
  `sX : X ⟶ Spec k`, a set of Weil `ℝ`-divisors. The multiplier ideal of a Weil `ℝ`-divisor `D` is
  that of an `ℝ`-Cartier divisor whose Weil `ℝ`-divisor is `D` (`Intersection.IsWeilRDivisorOf`),
  recorded by its sections over the opens of `X` as subsets of `K(X)`
  (`Intersection.IsMultiplierIdeal`). The dominating `D` is given together with such an `ℝ`-Cartier
  divisor and its multiplier ideal `J₀`; the inclusion is asserted for every multiplier ideal of
  every `ℝ`-Cartier divisor with Weil `ℝ`-divisor `Dᵢ`.
* The finitely many `Dᵢ` are a family indexed by a finite nonempty type.
* [lazarsfeld2004] works over `ℂ`; the statement is over any algebraically closed field of
  characteristic zero, where log resolutions and Bertini's theorem for free linear systems hold.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

open MMP.Intersection (RCartierDivisor IsWeilRDivisorOf IsMultiplierIdeal IsWeilPullback
  IsWeilDivisorOfCartier HasSNCSupport IsRelativeCanonicalDivisor multiplierIdealSections)
open TensorProduct TopologicalSpace

section Aux

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : MMP.Intersection.PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' MMP.Intersection.cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((MMP.Intersection.isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ MMP.Intersection.cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (MMP.Intersection.isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact MMP.Intersection.notMem_cartierSupport_of_isArtinianRing A (genericPoint X)
    (hdense (Set.mem_univ _))

/-- The pull-back of an integral Cartier divisor is the Weil pull-back of an `ℝ`-Cartier divisor
with the same Weil divisor. -/
private theorem bridge {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (μ : Y ⟶ X) [IsDominant μ]
    {N : Divisor X} (hN : N.IsCartier)
    {hB : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ N.supp}
    {N' : Divisor Y} (h : N.IsPullback μ hB N') :
    ∃ A : RCartierDivisor X, IsWeilRDivisorOf A (Divisor.toRDivisor N) ∧
      IsWeilPullback μ A (Divisor.toRDivisor N') := by
  classical
  haveI : IsNoetherian Y := {}
  obtain ⟨A₀, hA₀⟩ := MMP.Mori.Divisor.IsCartier.exists_isWeilDivisorOfCartier hN
  obtain ⟨A₀', hA₀'⟩ :=
    MMP.Intersection.exists_isPullback (pullbackCondition_of_isDominant μ A₀)
  obtain ⟨w, hw⟩ := MMP.Intersection.exists_isWeilDivisorOfCartier A₀'
  have h1 : N.IsPullback μ hB w :=
    MMP.Fourfold.isPullback_of_isWeilDivisorOfCartier μ hA₀ hA₀' hw hB
  have h2 : w = N' := Divisor.IsPullback.eq hN h1 h
  subst h2
  refine ⟨MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor ℝ A₀, ?_, ?_⟩
  · exact ⟨1, fun _ => 1, fun _ => A₀, fun _ => N, by
      simp [MMP.Intersection.CartierDivisorWithCoeffs.IsRepresentation,
        MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor], fun _ => hA₀, by simp⟩
  · refine ⟨1, fun _ => 1, fun _ => A₀,
      MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor ℝ A₀',
      ⟨?_, fun _ => pullbackCondition_of_isDominant μ A₀, fun _ => A₀', ?_,
        fun _ => hA₀'⟩, ?_⟩
    · simp [MMP.Intersection.CartierDivisorWithCoeffs.IsRepresentation,
        MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor]
    · simp [MMP.Intersection.CartierDivisorWithCoeffs.IsRepresentation,
        MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor]
    · exact ⟨1, fun _ => 1, fun _ => A₀', fun _ => w, by
        simp [MMP.Intersection.CartierDivisorWithCoeffs.IsRepresentation,
          MMP.Intersection.CartierDivisorWithCoeffs.ofDivisor], fun _ => hw, by simp⟩

/-- A prime divisor of `Y` whose generic point maps off the support of a Cartier divisor `N` of
`X` is not a component of the pull-back of `N`. -/
private theorem coeff_eq_zero_of_notMem_supp {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] (μ : Y ⟶ X) [IsDominant μ] {N : Divisor X}
    {hB : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ N.supp}
    {N' : Divisor Y} (h : N.IsPullback μ hB N') (E : PrimeDivisor Y)
    (hE : μ E.genericPoint ∉ N.supp) : N'.coeff E = 0 := by
  classical
  let U : X.Opens := ⟨(N.supp : Set X)ᶜ, N.supp.isClosed.isOpen_compl⟩
  have hφ : N.IsLocalEquation U 1 := by
    intro P ⟨x, hxP, hxU⟩
    rw [PrimeDivisor.ord_one]
    by_contra hne
    exact hxU (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, hne, hxP⟩)
  have := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' μ h hφ E hE
  simpa using this

/-- On a smooth variety every `ℝ`-divisor is the Weil `ℝ`-divisor of an `ℝ`-Cartier divisor. -/
private theorem exists_isWeilRDivisorOf_of_isSmoothScheme {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] {sX : X ⟶ Spec (.of k)} (hXs : IsSmoothScheme sX) (E : RDivisor X) :
    ∃ D : RCartierDivisor X, IsWeilRDivisorOf D E := by
  classical
  have hreg := MMP.Resolution.Bridges.isRegular_of_isSmoothScheme sX hXs
  choose A hA using fun P : PrimeDivisor X =>
    (MMP.Resolution.Bridges.uniqueFactorization_and_exists_isWeilDivisorOfCartier).2 X hreg
      (Finsupp.single P 1)
  let e := E.support.equivFin
  let P : Fin E.support.card → PrimeDivisor X := fun i => (e.symm i).1
  refine ⟨∑ i, A (P i) ⊗ₜ E (P i), E.support.card, fun i => E (P i), fun i => A (P i),
    fun i => Finsupp.single (P i) 1, rfl, fun i => hA _, ?_⟩
  have h1 : ∀ i, E (P i) • Divisor.toRDivisor (Finsupp.single (P i) 1 : Divisor X) =
      Finsupp.single (P i) (E (P i)) := by
    intro i
    ext Q
    simp only [DivisorWithCoeffs.coeff_apply] at *
    simp only [Divisor.toRDivisor, Finsupp.smul_apply, smul_eq_mul]
    change E (P i) * ((Finsupp.single (P i) (1 : ℤ) Q : ℤ) : ℝ) = Finsupp.single (P i) (E (P i)) Q
    by_cases hQ : P i = Q
    · subst hQ; simp
    · simp [Finsupp.single_apply, hQ]
  simp_rw [h1]
  rw [Equiv.sum_comp e.symm (fun x : E.support => Finsupp.single x.1 (E x.1)),
    Finset.sum_coe_sort E.support (fun x => Finsupp.single x (E x))]
  exact (Finsupp.sum_single E).symm

/-- Every `ℝ`-divisor on a Noetherian integral scheme has a Weil divisor. -/
private theorem exists_isWeilRDivisorOf_aux {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [NoetherianSpace X] (D : RCartierDivisor X) :
    ∃ w, IsWeilRDivisorOf D w := by
  obtain ⟨m, c, A, hA⟩ := MMP.Intersection.CartierDivisorWithCoeffs.exists_isRepresentation D
  choose wA hwA using fun i => MMP.Intersection.exists_isWeilDivisorOfCartier (A i)
  exact ⟨_, m, c, A, wA, hA, hwA, rfl⟩

/-- Along a dominant morphism of Noetherian integral schemes, every `ℝ`-divisor has the Weil
divisor of a pull-back. -/
private theorem exists_isWeilPullback_aux {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X'] [NoetherianSpace X']
    (μ : X' ⟶ X) [IsDominant μ] (D : RCartierDivisor X) : ∃ F, IsWeilPullback μ D F := by
  obtain ⟨m, c, A, hA⟩ := MMP.Intersection.CartierDivisorWithCoeffs.exists_isRepresentation D
  choose A' hA' using fun i =>
    MMP.Intersection.exists_isPullback (pullbackCondition_of_isDominant μ (A i))
  obtain ⟨F, hF⟩ := exists_isWeilRDivisorOf_aux (∑ i, A' i ⊗ₜ c i)
  exact ⟨F, m, c, A, _,
    ⟨hA, fun i => pullbackCondition_of_isDominant μ (A i), A', rfl, hA'⟩, hF⟩

/-- The Weil divisor of the pull-back of an `ℝ`-divisor on a smooth variety has no component
along a prime divisor whose generic point maps off the support of the divisor. -/
private theorem coeff_eq_zero_of_isWeilPullback {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (hX : IsVariety k sX) (hXs : IsSmoothScheme sX)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (μ : Y ⟶ X)
    [IsDominant μ] (E : PrimeDivisor Y) (R : RDivisor X) :
    (∀ Q ∈ R.support, μ E.genericPoint ∉ Q.support) →
    ∀ (Rc : RCartierDivisor X) (FR : RDivisor Y), IsWeilRDivisorOf Rc R →
      IsWeilPullback μ Rc FR → FR.coeff E = 0 := by
  classical
  haveI : IsNoetherian Y := {}
  induction R using Finsupp.induction with
  | zero =>
    intro _ Rc FR hR hF
    have := MMP.Intersection.IsWeilPullback.coeff_eq_smul_add_smul_of_isWeilRDivisorOf
      (a := 0) (b := 0) hX hXs hR hR hR (by simp) hF hF hF E
    simpa using this
  | single_add a b f ha hb ih =>
    intro hsupp Rc FR hR hF
    have hfa : f a = 0 := Finsupp.notMem_support_iff.mp ha
    have hsa : a ∈ (Finsupp.single a b + f).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same, hfa, add_zero]
      exact hb
    have hsf : ∀ Q ∈ f.support, Q ∈ (Finsupp.single a b + f).support := by
      intro Q hQ
      have hQa : a ≠ Q := fun h => ha (h ▸ hQ)
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hQa.symm, zero_add]
      exact Finsupp.mem_support_iff.mp hQ
    obtain ⟨Ac, hAc⟩ := exists_isWeilRDivisorOf_of_isSmoothScheme hXs (Finsupp.single a b)
    obtain ⟨Bc, hBc⟩ := exists_isWeilRDivisorOf_of_isSmoothScheme hXs f
    obtain ⟨FA, hFA⟩ := exists_isWeilPullback_aux μ Ac
    obtain ⟨FB, hFB⟩ := exists_isWeilPullback_aux μ Bc
    have h1 := MMP.Intersection.IsWeilPullback.coeff_eq_smul_add_smul_of_isWeilRDivisorOf
      (a := 1) (b := 1) hX hXs hAc hBc hR (by simp) hFA hFB hF E
    have h2 : FB.coeff E = 0 := ih (fun Q hQ => hsupp Q (hsf Q hQ)) Bc FB hBc hFB
    have hQc : Divisor.IsCartier (Finsupp.single a 1 : Divisor X) :=
      MMP.Fourfold.isCartier_of_isSmoothScheme hXs _
    obtain ⟨Qp, hQp⟩ := hQc.exists_isPullback (f := μ)
      (fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant μ _ Z)
    obtain ⟨A₁, hA₁w, hA₁p⟩ := bridge μ hQc hQp
    have hQa : Divisor.toRDivisor (Finsupp.single a 1 : Divisor X) = Finsupp.single a (1 : ℝ) := by
      ext Q
      rw [Divisor.coeff_toRDivisor]
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
    have h3 := MMP.Intersection.IsWeilPullback.coeff_eq_smul_add_smul_of_isWeilRDivisorOf
      (a := b) (b := 0) hX hXs hA₁w hA₁w hAc (by rw [hQa]; simp) hA₁p hA₁p hFA E
    have hnot : μ E.genericPoint ∉ DivisorWithCoeffs.supp (Finsupp.single a 1 : Divisor X) := by
      intro hx
      obtain ⟨Q, hQ0, hQx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hx
      have : Q = a := by
        by_contra hne
        apply hQ0
        simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hne]
      subst this
      exact hsupp Q hsa hQx
    have h4 := coeff_eq_zero_of_notMem_supp μ hQp E hnot
    rw [Divisor.coeff_toRDivisor, h4] at h3
    rw [h1, h2]
    simp at h3
    simp [h3]

open Classical in
/-- The coefficients of a reduced sum of prime divisors. -/
private theorem coeff_sum_single {X : Scheme.{u}} (S : Finset (PrimeDivisor X))
    (Q : PrimeDivisor X) :
    DivisorWithCoeffs.coeff (∑ E ∈ S, Finsupp.single E (1 : ℤ) : Divisor X) Q =
      if Q ∈ S then 1 else 0 := by
  classical
  simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]

private theorem toRDivisor_apply' {X : Scheme.{u}} (D : Divisor X) (P : PrimeDivisor X) :
    (Divisor.toRDivisor D) P = (D P : ℝ) := rfl

/-- The round-down of an effective `ℝ`-divisor is effective. -/
private theorem roundDown_nonneg {X : Scheme.{u}} (E : RDivisor X) (hE : 0 ≤ E) :
    0 ≤ MMP.Intersection.WeilRDivisor.roundDown E := by
  intro P
  have h := MMP.Intersection.WeilRDivisor.coeff_roundDown E P
  have h0 : (0 : ℝ) ≤ E P := hE P
  have : (0 : ℤ) ≤ ⌊DivisorWithCoeffs.coeff E P⌋ := Int.floor_nonneg.mpr h0
  rw [← h] at this
  exact this

open Proof_thm_p09a_multiplier_ideal_independent_of_resolution in
/-- A multiplier ideal of `D` is computed on any proper birational morphism `μ` from a smooth
variety on which the Weil divisor of a pull-back of `D` has simple normal crossing support. -/
private theorem eq_multiplierIdealSections_of_isProper {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)} (hX : IsVariety k sX)
    (hXs : IsSmoothScheme sX) {μ : Y ⟶ X} [IsProper μ] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsDominant μ] (hbir : IsBirationalMorphism μ) (hYv : IsVariety k (μ ≫ sX))
    (hYs : IsSmoothScheme (μ ≫ sX)) {D : RCartierDivisor X} {F : RDivisor Y}
    (hF : IsWeilPullback μ D F) (hsnc : HasSNCSupport (μ ≫ sX) F)
    {K : Y.CartierDivisor} (hK : IsRelativeCanonicalDivisor sX μ K) {wK : Divisor Y}
    (hwK : IsWeilDivisorOfCartier K wK) {J : X.Opens → Set X.functionField}
    (hJ : IsMultiplierIdeal sX D J) :
    J = multiplierIdealSections μ (wK - MMP.Intersection.WeilRDivisor.roundDown F) := by
  classical
  haveI := hX
  haveI : LocallyOfFiniteType sX := hX.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : IsVariety k (μ ≫ sX) := hYv
  obtain ⟨X₂, μ₂, ⟨hlog, i1, i2, i3, i4, K₂, wK₂, F₂, hK₂, hwK₂, hF₂, rfl⟩⟩ := hJ
  obtain ⟨hp₂, hb₂, hv₂, hs₂, F₂', E₂, hF₂', -, hjoint₂⟩ := hlog
  haveI := i1
  haveI := i2
  haveI := i3
  haveI := i4
  haveI : IsVariety k (μ₂ ≫ sX) := hv₂
  have hpc := pullbackCondition_of_isDominant μ
  have hpc₂ := pullbackCondition_of_isDominant μ₂
  have hsnc₂ : HasSNCSupport (μ₂ ≫ sX) F₂ := by
    have heq : F₂' = F₂ :=
      (isWeilRDivisorOf_rPullback hpc₂ hF₂').unique (isWeilRDivisorOf_rPullback hpc₂ hF₂)
    subst heq
    refine hjoint₂.reducedDivisorOf ?_
    rw [MMP.Intersection.reducedUnion, MMP.Intersection.support_reducedDivisorOf]
    exact Finset.subset_biUnion_of_mem
      (fun j => (![F₂', Divisor.toRDivisor E₂] j).support) (Finset.mem_univ 0)
  refine (MMP.Intersection.multiplierIdealSections_sub_roundDown_eq_of_weilPullback_eq (k := k)
    hXs hYs hs₂ hbir hp₂ hb₂ (isWeilRDivisorOf_rPullback hpc hF) hsnc
    (isWeilRDivisorOf_rPullback hpc₂ hF₂) hsnc₂ ?_ hK hwK hK₂ hwK₂).symm
  intro V g₁ g₂ hvV _ _ hbg₁ _ hbg₂ hcomm
  have : IsIntegral V := hvV.toIsIntegral
  have : LocallyOfFiniteType (g₁ ≫ μ ≫ sX) := hvV.toLocallyOfFiniteType
  have : QuasiCompact (g₁ ≫ μ ≫ sX) := hvV.toQuasiCompact
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (g₁ ≫ μ ≫ sX)
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (g₁ ≫ μ ≫ sX)
  have : IsNoetherian V := {}
  have := hbg₁.isDominant
  have := hbg₂.isDominant
  have hh := pullbackCondition_of_isDominant (g₁ ≫ μ)
  obtain ⟨F', hF'⟩ := exists_isWeilRDivisorOf_aux (rPullback (g₁ ≫ μ) hh D)
  exact ⟨F', isWeilPullback_rPullback rfl hpc (pullbackCondition_of_isDominant g₁) hh D hF',
    isWeilPullback_rPullback hcomm.symm hpc₂ (pullbackCondition_of_isDominant g₂) hh D hF'⟩

/-- **Comparing multiplier ideals on a proper birational model.** If `⌊F⌋ ≤ ⌊F'⌋` for the Weil
divisors `F`, `F'` of the pull-backs of `D`, `D'` to a smooth variety `Y` proper and birational
over `X`, both having simple normal crossing support, then `𝒥(X, D') ⊆ 𝒥(X, D)`. -/
private theorem subset_of_coeff_roundDown_le_of_isProper {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)} (hX : IsVariety k sX)
    (hXs : IsSmoothScheme sX) {μ : Y ⟶ X} [IsProper μ] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [IsDominant μ] (hbir : IsBirationalMorphism μ)
    (hYv : IsVariety k (μ ≫ sX)) (hYs : IsSmoothScheme (μ ≫ sX)) {D D' : RCartierDivisor X}
    {F F' : RDivisor Y} (hF : IsWeilPullback μ D F) (hF' : IsWeilPullback μ D' F')
    (hsnc : HasSNCSupport (μ ≫ sX) F) (hsnc' : HasSNCSupport (μ ≫ sX) F')
    (hFF' : ∀ E : PrimeDivisor Y, (MMP.Intersection.WeilRDivisor.roundDown F).coeff E ≤
      (MMP.Intersection.WeilRDivisor.roundDown F').coeff E)
    {J J' : X.Opens → Set X.functionField} (hJ : IsMultiplierIdeal sX D J)
    (hJ' : IsMultiplierIdeal sX D' J') (U : X.Opens) : J' U ⊆ J U := by
  classical
  haveI := hX
  haveI : IsNoetherian Y := {}
  obtain ⟨K, hK⟩ := MMP.Intersection.exists_isRelativeCanonicalDivisor_floor hXs hYs hbir
  obtain ⟨wK, hwK⟩ := MMP.Intersection.exists_isWeilDivisorOfCartier K
  rw [eq_multiplierIdealSections_of_isProper hX hXs hbir hYv hYs hF' hsnc' hK hwK hJ',
    eq_multiplierIdealSections_of_isProper hX hXs hbir hYv hYs hF hsnc hK hwK hJ]
  refine MMP.Intersection.multiplierIdealSections_mono_floor μ (fun P => ?_) U
  have e : ∀ F : RDivisor Y, (wK - MMP.Intersection.WeilRDivisor.roundDown F).coeff P =
      wK.coeff P - ⌊F.coeff P⌋ := fun F => by
    rw [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply,
      ← DivisorWithCoeffs.coeff_apply, ← DivisorWithCoeffs.coeff_apply,
      MMP.Intersection.WeilRDivisor.coeff_roundDown]
  have h := hFF' P
  rw [MMP.Intersection.WeilRDivisor.coeff_roundDown,
    MMP.Intersection.WeilRDivisor.coeff_roundDown] at h
  rw [e, e]
  omega

/-- The fractional part `a • D₁ - ⌊a • D₁⌋` of an `ℝ`-divisor is effective and supported on the
support of `D₁`. -/
private theorem fract_smul_sub_roundDown {X : Scheme.{u}} (D₁ : RDivisor X) (a : ℝ) :
    (∀ Q, 0 ≤ (a • D₁ - Divisor.toRDivisor
      (MMP.Intersection.WeilRDivisor.roundDown (a • D₁)) : RDivisor X).coeff Q) ∧
    ∀ Q, (a • D₁ - Divisor.toRDivisor
      (MMP.Intersection.WeilRDivisor.roundDown (a • D₁)) : RDivisor X).coeff Q ≠ 0 →
      Q ∈ D₁.support := by
  have hRc : ∀ Q, (a • D₁ - Divisor.toRDivisor
      (MMP.Intersection.WeilRDivisor.roundDown (a • D₁)) : RDivisor X).coeff Q =
      Int.fract (a * D₁.coeff Q) := by
    intro Q
    have h := MMP.Intersection.WeilRDivisor.coeff_roundDown (a • D₁) Q
    have h1 : (a • D₁ - Divisor.toRDivisor
        (MMP.Intersection.WeilRDivisor.roundDown (a • D₁)) : RDivisor X).coeff Q =
        a * D₁.coeff Q -
          (((MMP.Intersection.WeilRDivisor.roundDown (a • D₁)).coeff Q : ℤ) : ℝ) := by
      simp [DivisorWithCoeffs.coeff_apply, toRDivisor_apply']
    have h2 : ⌊(a • D₁).coeff Q⌋ = ⌊a * D₁.coeff Q⌋ := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [h1, h, h2, Int.fract]
  refine ⟨fun Q => by rw [hRc]; exact Int.fract_nonneg _, fun Q hQ => ?_⟩
  rw [Finsupp.mem_support_iff]
  intro h0
  apply hQ
  rw [hRc]
  have : D₁.coeff Q = 0 := h0
  simp [this]

/-- Clearing denominators: `p⁻¹ (N + π + (p D₁ - N)) = D₁ + p⁻¹ π`. -/
private theorem inv_smul_add_smul_sub {X : Scheme.{u}} (D₁ : RDivisor X) (N π : Divisor X) {p : ℝ}
    (hp : 0 < p) :
    (1 / p) • (Divisor.toRDivisor (N + π) + (p • D₁ - Divisor.toRDivisor N)) =
      D₁ + (1 / p) • Divisor.toRDivisor π := by
  ext Q
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.smul_apply, Finsupp.add_apply,
    Finsupp.sub_apply, smul_eq_mul, toRDivisor_apply']
  push_cast
  linear_combination (D₁ Q) * (mul_one_div_cancel hp.ne' : p * (1 / p) = 1)

/-- If `p (D - D₁) = div π` then `D = D₁ + p⁻¹ div π`. -/
private theorem eq_add_inv_smul {X : Scheme.{u}} {D D₁ : RDivisor X} {π : Divisor X} {p : ℝ}
    (hp : 0 < p) (h : p • (D - D₁) = Divisor.toRDivisor π) :
    D = D₁ + (1 / p) • Divisor.toRDivisor π := by
  rw [← h, smul_smul, one_div, inv_mul_cancel₀ hp.ne', one_smul]
  abel

/-- An effective `ℝ`-divisor `D₀ = D₁ + p⁻¹ div s` with `D₁ ∈ 𝔈(L)` lies in `𝔈(L)`. -/
private theorem mem_rationalLinearSystemOver_of_eq_add_inv_smul {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {L D₁ D₀ : RDivisor X} (h₁ : D₁ ∈ rationalLinearSystemOver sX L)
    (h₀ : 0 ≤ D₀) {p : ℕ} (s : (RationalFunctions X)ˣ)
    (h : D₀ = D₁ + (1 / (p : ℝ)) • Divisor.toRDivisor (principalDivisor s)) :
    D₀ ∈ rationalLinearSystemOver sX L := by
  refine ⟨h₀, (qLinearlyEquivalentOver_iff_qLinearlyEquivalent sX _ _).2 ?_⟩
  obtain ⟨m, q, φ, hq⟩ := (qLinearlyEquivalentOver_iff_qLinearlyEquivalent sX _ _).1 h₁.2
  refine ⟨m + 1, Fin.cons ((1 : ℚ) / p) q, Fin.cons s φ, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← hq, h]
  push_cast
  abel

/-- A divisor whose components all lie among those of an snc divisor `B` has snc support. -/
private theorem hasSNCSupport_of_coeff_ne_zero {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    {f : X ⟶ Y} {F : RDivisor X} {B : Divisor X} (hB : MMP.Intersection.IsSNCDivisor f B)
    (h : ∀ E, F.coeff E ≠ 0 → B.coeff E ≠ 0) : HasSNCSupport f F := by
  classical
  refine MMP.Intersection.IsSNCDivisor.of_support_subset hB
    (MMP.Intersection.isReducedEffective_reducedDivisorOf _) ?_
  change (MMP.Intersection.reducedDivisorOf F.support).support ⊆ B.support
  rw [MMP.Intersection.support_reducedDivisorOf]
  exact fun E hE => Finsupp.mem_support_iff.mpr (h E (Finsupp.mem_support_iff.mp hE))

/-- The floor comparison behind the domination of multiplier ideals: with `p ≥ 2`, if `f ≤ m` and
either `h = 0`, or `h = 1` and `f = r = 0`, then `⌊p⁻¹ (f + h) + p⁻¹ r⌋ ≤ ⌊p⁻¹ m + p⁻¹ r⌋`. -/
private theorem floor_inv_mul_add_le {p : ℝ} (hp : 2 ≤ p) {f h m : ℤ} {r : ℝ} (hfm : f ≤ m)
    (hcase : (h = 1 ∧ f = 0 ∧ r = 0) ∨ h = 0) :
    ⌊1 / p * ((f + h : ℤ) : ℝ) + 1 / p * r⌋ ≤ ⌊1 / p * (m : ℝ) + 1 / p * r⌋ := by
  have hp0 : (0 : ℝ) < 1 / p := one_div_pos.mpr (by linarith)
  have hp1 : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  rcases hcase with ⟨rfl, rfl, rfl⟩ | rfl
  · have hz : ⌊1 / p * (((0 : ℤ) + 1 : ℤ) : ℝ) + 1 / p * 0⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      constructor <;> push_cast <;> linarith
    refine le_trans hz.le (Int.floor_nonneg.mpr ?_)
    have hm : (0 : ℝ) ≤ m := by exact_mod_cast hfm
    have := mul_nonneg hp0.le hm
    linarith
  · apply Int.floor_le_floor
    have := mul_le_mul_of_nonneg_left (show (f : ℝ) ≤ m by exact_mod_cast hfm) hp0.le
    push_cast
    linarith

/-- The floor comparison of `floor_inv_mul_add_le` in terms of the vanishing pattern of the
coefficients: `h ∈ {0, 1}`, `h ≠ 0` forces `g = 0`, `f ≠ 0` forces `g ≠ 0`, and `g = 0` forces
`r = 0`. -/
private theorem floor_inv_mul_add_le_of_cases {p : ℝ} (hp : 2 ≤ p) {f h m g : ℤ} {r : ℝ}
    (hfm : f ≤ m) (hh : h = 0 ∨ h = 1) (hhg : h ≠ 0 → g = 0) (hfg : f ≠ 0 → g ≠ 0)
    (hr : g = 0 → r = 0) :
    ⌊1 / p * ((f + h : ℤ) : ℝ) + 1 / p * r⌋ ≤ ⌊1 / p * (m : ℝ) + 1 / p * r⌋ := by
  refine floor_inv_mul_add_le hp hfm ?_
  rcases hh with rfl | rfl
  · exact Or.inr rfl
  · have hg := hhg one_ne_zero
    exact Or.inl ⟨rfl, not_not.mp fun hne => hfg hne hg, hr hg⟩

end Aux

/-- **Finitely many representatives are dominated by one** (Lazarsfeld §11.1): on a smooth variety
`X` over an algebraically closed field of characteristic zero, for finitely many (at least one)
`Dᵢ ∈ 𝔈(L) = rationalLinearSystemOver sX L` there is `D ∈ 𝔈(L)`, with an `ℝ`-Cartier divisor
`Dc` of Weil `ℝ`-divisor `D` and multiplier ideal `J₀ = 𝒥(X, D)`, such that every multiplier
ideal `𝒥(X, Dᵢ)` is contained in `J₀` over every open of `X`. -/
@[mmp "lem_ami_asymptotic_directed"]
public theorem exists_mem_rationalLinearSystemOver_isMultiplierIdeal_subset
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} (hX : IsVariety k sX) (hXs : IsSmoothScheme sX)
    (L : RDivisor X) {ι : Type*} [Finite ι] [Nonempty ι] (D : ι → RDivisor X)
    (hD : ∀ i, D i ∈ rationalLinearSystemOver sX L) :
    ∃ D₀ ∈ rationalLinearSystemOver sX L, ∃ D₀c : RCartierDivisor X, IsWeilRDivisorOf D₀c D₀ ∧
      ∃ J₀ : X.Opens → Set X.functionField, IsMultiplierIdeal sX D₀c J₀ ∧
        ∀ (i : ι) (Dc : RCartierDivisor X) (J : X.Opens → Set X.functionField),
          IsWeilRDivisorOf Dc (D i) → IsMultiplierIdeal sX Dc J → ∀ U : X.Opens, J U ⊆ J₀ U := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  haveI := hX
  obtain ⟨p, hp2, ψ, hψ1, hψ⟩ :=
    exists_smul_sub_eq_principalDivisor_of_mem_rationalLinearSystemOver sX L D hD i₀
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set N₁ : Divisor X := MMP.Intersection.WeilRDivisor.roundDown ((p : ℝ) • D i₀)
  have hψN : ∀ i, 0 ≤ N₁ + principalDivisor (ψ i) := fun i => by
    rw [← (hψ i).2]
    exact roundDown_nonneg _ (smul_nonneg hp0.le (hD i).1)
  set S : Finset (PrimeDivisor X) := Finset.univ.biUnion fun i => (D i).support with hS
  set Δ : Divisor X := ∑ Q ∈ S, Finsupp.single Q (1 : ℤ) with hΔ
  have hΔS : ∀ Q ∈ S, Δ.coeff Q ≠ 0 := by
    intro Q hQ
    rw [hΔ, coeff_sum_single, if_pos hQ]
    exact one_ne_zero
  have hSupp : ∀ Q ∈ S, (Q.support : Set X) ⊆ Δ.supp := fun Q hQ x hx =>
    DivisorWithCoeffs.mem_supp_iff.mpr ⟨Q, hΔS Q hQ, hx⟩
  have hSD : ∀ (j : ι) (Q : PrimeDivisor X), Q ∈ (D j).support → Q ∈ S := fun j Q hQ => by
    rw [hS, Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ _, hQ⟩
  obtain ⟨Y, μ, hYv, hsm, hproj, hbir, hrest⟩ :=
    MMP.Mori.Divisor.exists_principalization_of_nonneg_add_principalDivisor hX hXs Δ N₁ ψ hψN
  obtain ⟨hYloc, hYnorm, hrest⟩ := hrest
  haveI := hYloc
  haveI := hYnorm
  obtain ⟨P, F, G, hP, hF0, hGsnc, hPF, hfree, hFG, hG2, hGΔ⟩ := hrest
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType (μ ≫ sX) := hYv.toLocallyOfFiniteType
  haveI : IsProper μ := hproj.isProper
  haveI : IsDominant μ := hbir.isDominant
  haveI : QuasiCompact (μ ≫ sX) := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  have hres : IsSmoothResolution sX μ := ⟨inferInstance, hbir, hsm⟩
  have hN₁c : N₁.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hXs N₁
  obtain ⟨c, s, hs, hN0, H, hHred, ⟨hBs, hpb⟩, hdisj, hHG⟩ :=
    MMP.Mori.Divisor.exists_isPullback_eq_add_isSNCDivisor hX hres hN₁c ψ P hP hF0
      (fun i => sub_nonneg.mp (hPF i)) hfree hGsnc
  set N₀ : Divisor X := N₁ + principalDivisor s
  set R : RDivisor X := (p : ℝ) • D i₀ - Divisor.toRDivisor N₁
  set D₀ : RDivisor X := (1 / (p : ℝ)) • (Divisor.toRDivisor N₀ + R) with hD₀
  obtain ⟨hRnn, hRS⟩ := fract_smul_sub_roundDown (D i₀) (p : ℝ)
  have hD₀c : ∀ Q, D₀.coeff Q = (1 / (p : ℝ)) * (((N₀.coeff Q : ℤ) : ℝ) + R.coeff Q) := by
    intro Q
    simp [hD₀, DivisorWithCoeffs.coeff_apply, toRDivisor_apply', mul_add]
  have hD₀nn : 0 ≤ D₀ := fun Q => by
    have h1 : (0 : ℝ) ≤ ((N₀.coeff Q : ℤ) : ℝ) := by exact_mod_cast hN0 Q
    have h2 : 0 ≤ R.coeff Q := hRnn Q
    change (0 : ℝ) ≤ D₀.coeff Q
    rw [hD₀c]
    positivity
  have hD₀eq : D₀ = D i₀ + (1 / (p : ℝ)) • Divisor.toRDivisor (principalDivisor s) :=
    inv_smul_add_smul_sub (D i₀) N₁ (principalDivisor s) hp0
  have hD₀mem : D₀ ∈ rationalLinearSystemOver sX L :=
    mem_rationalLinearSystemOver_of_eq_add_inv_smul (hD i₀) hD₀nn s hD₀eq
  refine ⟨D₀, hD₀mem, ?_⟩
  obtain ⟨D₀c, hD₀w⟩ := exists_isWeilRDivisorOf_of_isSmoothScheme hXs D₀
  obtain ⟨J₀, hJ₀⟩ := (MMP.Intersection.existsUnique_isMultiplierIdeal sX hXs D₀c).exists
  refine ⟨D₀c, hD₀w, J₀, hJ₀, ?_⟩
  intro i Dc J hDc hJ U
  haveI : IsNoetherian Y := {}
  have hsubΔ : ∀ (E : PrimeDivisor Y) (Q : PrimeDivisor X), Q ∈ S →
      μ E.genericPoint ∈ Q.support → μ '' E.support ⊆ Δ.supp := by
    intro E Q hQ hx
    rw [MMP.Mori.PrimeDivisor.image_support_eq_closure E μ.isClosedMap]
    refine (closure_minimal (Set.singleton_subset_iff.mpr hx) ?_).trans (hSupp Q hQ)
    rw [PrimeDivisor.support_eq_closure]
    exact isClosed_closure
  obtain ⟨hBi, hPi⟩ := hP i
  obtain ⟨Ai, hAiw, hAip⟩ :=
    bridge μ (MMP.Fourfold.isCartier_of_isSmoothScheme hXs _) hPi
  obtain ⟨A₀, hA₀w, hA₀p⟩ :=
    bridge μ (MMP.Fourfold.isCartier_of_isSmoothScheme hXs N₀) hpb
  obtain ⟨Rc, hRw⟩ := exists_isWeilRDivisorOf_of_isSmoothScheme hXs R
  obtain ⟨FR, hFR⟩ := exists_isWeilPullback_aux μ Rc
  obtain ⟨F₀, hF₀⟩ := exists_isWeilPullback_aux μ D₀c
  obtain ⟨Fi, hFi⟩ := exists_isWeilPullback_aux μ Dc
  have hDi : D i = (1 / (p : ℝ)) • Divisor.toRDivisor (N₁ + principalDivisor (ψ i)) +
      (1 / (p : ℝ)) • R := by
    rw [← smul_add]
    exact (eq_add_inv_smul hp0 (hψ i).1).trans
      (inv_smul_add_smul_sub (D i₀) N₁ _ hp0).symm
  have hK₀ : ∀ E, F₀.coeff E = 1 / (p : ℝ) * (((F + H).coeff E : ℤ) : ℝ) +
      1 / (p : ℝ) * FR.coeff E := by
    intro E
    have := MMP.Intersection.IsWeilPullback.coeff_eq_smul_add_smul_of_isWeilRDivisorOf
      (a := 1 / (p : ℝ)) (b := 1 / (p : ℝ)) hX hXs hA₀w hRw hD₀w
      (by rw [hD₀, smul_add]) hA₀p hFR hF₀ E
    rw [this, Divisor.coeff_toRDivisor]
  have hKi : ∀ E, Fi.coeff E = 1 / (p : ℝ) * (((P i).coeff E : ℤ) : ℝ) +
      1 / (p : ℝ) * FR.coeff E := by
    intro E
    have := MMP.Intersection.IsWeilPullback.coeff_eq_smul_add_smul_of_isWeilRDivisorOf
      (a := 1 / (p : ℝ)) (b := 1 / (p : ℝ)) hX hXs hAiw hRw hDc hDi hAip hFR hFi E
    rw [this, Divisor.coeff_toRDivisor]
  have hFR0 : ∀ E : PrimeDivisor Y, G.coeff E = 0 → FR.coeff E = 0 := by
    intro E hE
    refine coeff_eq_zero_of_isWeilPullback hX hXs μ E R (fun Q hQ hx => ?_) Rc FR hRw hFR
    exact hGΔ E (hsubΔ E Q (hSD i₀ Q (hRS Q (Finsupp.mem_support_iff.mp hQ))) hx) hE
  have hFi0 : ∀ E : PrimeDivisor Y, G.coeff E = 0 → Fi.coeff E = 0 := by
    intro E hE
    exact coeff_eq_zero_of_isWeilPullback hX hXs μ E (D i)
      (fun Q hQ hx => hGΔ E (hsubΔ E Q (hSD i Q hQ) hx) hE) Dc Fi hDc hFi
  have hGnn : ∀ E, 0 ≤ G.coeff E := fun E => by
    rcases hGsnc.1 E with h | h <;> rw [h] <;> norm_num
  have hHnn : ∀ E, 0 ≤ H.coeff E := fun E => by
    rcases hHred E with h | h <;> rw [h] <;> norm_num
  have hsnc₀ : HasSNCSupport (μ ≫ sX) F₀ := by
    refine hasSNCSupport_of_coeff_ne_zero hHG fun E hE hz => hE ?_
    have hHG0 : H.coeff E + G.coeff E = 0 := by
      simpa only [DivisorWithCoeffs.coeff_add] using hz
    have h1 : H.coeff E = 0 := by linarith [hHnn E, hGnn E]
    have h2 : G.coeff E = 0 := by linarith [hHnn E, hGnn E]
    have h3 : F.coeff E = 0 := not_not.mp fun h => hFG E h h2
    rw [hK₀, hFR0 E h2, DivisorWithCoeffs.coeff_add, h1, h3]
    simp
  have hsncᵢ : HasSNCSupport (μ ≫ sX) Fi :=
    hasSNCSupport_of_coeff_ne_zero hGsnc fun E hE hz => hE (hFi0 E hz)
  have hFF' : ∀ E : PrimeDivisor Y, (MMP.Intersection.WeilRDivisor.roundDown F₀).coeff E ≤
      (MMP.Intersection.WeilRDivisor.roundDown Fi).coeff E := by
    intro E
    rw [MMP.Intersection.WeilRDivisor.coeff_roundDown,
      MMP.Intersection.WeilRDivisor.coeff_roundDown, hK₀, hKi, DivisorWithCoeffs.coeff_add]
    refine floor_inv_mul_add_le_of_cases (by exact_mod_cast hp2)
      (by have h : (0 : ℤ) ≤ (P i).coeff E - F.coeff E := hPF i E; omega) (hHred E)
      (fun hH => ?_) (hFG E) (hFR0 E)
    by_contra hG
    exact (Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hH))
      (Finsupp.mem_support_iff.mpr hG)
  exact subset_of_coeff_roundDown_le_of_isProper hX hXs hbir hYv hsm hF₀ hFi hsnc₀ hsncᵢ hFF' hJ₀
    hJ U

end RDivisor

end MMP.Mori
