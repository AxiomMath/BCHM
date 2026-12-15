module
public import MMP.AlgebraicGeometry.Singularities.Dlt.LcDltCombination
public import MMP.AlgebraicGeometry.Singularities.Dlt.CombinationRoundDown
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleDlt
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleRoundDown
public import MMP.AlgebraicGeometry.Singularities.BoundaryComparison

/-!
# Mixing an lc boundary into a dlt one and adding general ample divisors

Let `(X, Δ♮)` be a divisorially log terminal pair with `⌊Δ♮⌋ = T` a prime divisor, let `G` be the
reduced divisor with support `Supp Δ♮`, and let `(f, Σ, G)` be a triple on `X` such that `f` is an
isomorphism over the open set of points at which `X` is smooth and `G` is snc. Let `A_1, …, A_l`
be a general family of ample `ℚ`-divisors over `U` with respect to `(f, Σ, G)`, and `(X, D)` a log
canonical pair with `coeff_T D = 1` and `Supp D ⊆ Supp Δ♮`. Then for `0 < ε ≤ 1` and
`0 ≤ s_i ≤ 1` the pair `(X, (1 - ε) D + ε Δ♮ + ∑ᵢ sᵢ Aᵢ)` is dlt with round-down `T`.

The combination `Θ⁰ = (1 - ε) D + ε Δ♮` is dlt with `⌊Θ⁰⌋ = T` and has the same support as
`Δ♮`; adding the general ample divisors keeps both properties.

## Main results

* `IsDivisoriallyLogTerminal.one_sub_smul_add_smul_add_sum_smul`: the dlt statement together
  with the round-down.

## Implementation notes

The variety is a `k`-scheme over a perfect field `k`; [BCHM] works over `k = ℂ`. Log canonicity
of `(X, D)` is `Flips.IsLogCanonical`, computed with some canonical divisor `K`; this includes that
`(X, D)` is a log pair. The family of ample `ℚ`-divisors may be general with respect to a whole
family of triples `τ`, of which one, `τ j`, is the triple `(f, Σ, G)`, and it is indexed by an
arbitrary finite type. That `π` is proper and `U` is a normal variety is not needed, and is not
assumed.

The open set `X°` of points at which `X` is smooth and `G` is snc is the union of the opens `V`
on which `(V, G|_V)` is log smooth, so "`f` is an isomorphism over `X°`" is stated as: `f ∣_ V`
is an isomorphism for every open `V` with `(V, G|_V)` log smooth. For a boundary `Θ`, `⌊Θ⌋ = T` is
`roundDown Θ = Finsupp.single T 1`, and `Supp D ⊆ Supp Δ♮` is the inclusion of the sets of
prime divisors with nonzero coefficient.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §§3.1, 5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The support of `(1 - ε) D + ε Δ` is the support of `Δ` when `D` and `Δ` are boundaries with
`Supp D ⊆ Supp Δ` and `0 < ε ≤ 1`. -/
public lemma coeff_one_sub_smul_add_smul_ne_zero_iff {D Δ : RDivisor X}
    (hDb : IsBoundary D) (hΔb : IsBoundary Δ) (hDΔ : D.support ⊆ Δ.support)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (P : Mori.PrimeDivisor X) :
    ((1 - ε) • D + ε • Δ).coeff P ≠ 0 ↔ Δ.coeff P ≠ 0 := by
  have hD0 : 0 ≤ D.coeff P := (hDb P).1
  have hΔ0 : 0 ≤ Δ.coeff P := (hΔb P).1
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hcoeff : ((1 - ε) • D + ε • Δ).coeff P = (1 - ε) * D.coeff P + ε * Δ.coeff P := by
    simp [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul]
  rw [hcoeff]
  constructor
  · intro h h0
    apply h
    have : D.coeff P = 0 := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 (hDΔ (Finsupp.mem_support_iff.2 hne)) h0
    rw [this, h0]
    ring
  · intro h
    have hpos : 0 < Δ.coeff P := lt_of_le_of_ne hΔ0 (Ne.symm h)
    exact (by linarith [mul_nonneg h1ε hD0, mul_pos hε0 hpos] :
      0 < (1 - ε) * D.coeff P + ε * Δ.coeff P).ne'

/-- **Mixing an lc boundary into a dlt one and adding general ample divisors.** Let `(X, Δ)` be
divisorially log terminal with `⌊Δ⌋ = T`, and let `A_i`, `i ∈ ι`, be a general family of ample
`ℚ`-divisors over `U` with respect to triples `τ`, where for one triple `τ j = (f, Σ, G)` the
divisor `G` is the reduced divisor with support `Supp Δ` and `f` is an isomorphism over every open
`V` on which `(V, G|_V)` is log smooth. If `(X, D)` is log canonical with `coeff_T D = 1` and
`Supp D ⊆ Supp Δ`, then for `0 < ε ≤ 1` and `0 ≤ s_i ≤ 1` the pair
`(X, (1 - ε) D + ε Δ + ∑ᵢ sᵢ Aᵢ)` is divisorially log terminal with round-down `T`. -/
@[mmp "lem_bsl_bad_plt_mixed_dlt"]
public theorem IsDivisoriallyLogTerminal.one_sub_smul_add_smul_add_sum_smul [PerfectField k]
    {π : X ⟶ U} {T : Mori.PrimeDivisor X} {Δ : RDivisor X}
    (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (hΔT : DivisorWithCoeffs.roundDown Δ = Finsupp.single T 1)
    {J : Type*} {τ : J → LogResolutionTriple sX} (j : J)
    (hG : (τ j).G = MMP.Intersection.reducedDivisor Δ)
    (hiso : ∀ V : X.Opens,
      IsLogSmooth (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor (τ j).G)) →
        IsIso ((τ j).f ∣_ V))
    {ι : Type*} [Fintype ι] {A : ι → QDivisor X} (hA : IsGeneralAmpleFamily sX π τ A)
    {n : ℕ} {K : Divisor X} {D : RDivisor X} (hD : IsLogCanonical sX n K D)
    (hDT : D.coeff T = 1) (hDΔ : D.support ⊆ Δ.support)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i)
    (hs1 : ∀ i, s i ≤ 1) :
    IsDivisoriallyLogTerminal sX
        ((1 - ε) • D + ε • Δ + ∑ i, s i • QDivisor.toRDivisor (A i)) ∧
      DivisorWithCoeffs.roundDown
          ((1 - ε) • D + ε • Δ + ∑ i, s i • QDivisor.toRDivisor (A i)) =
        Finsupp.single T 1 := by
  classical
  have hDb : IsBoundary D := hD.1.isBoundary
  have hΔb : IsBoundary Δ := hΔ.isBoundary
  have hX : IsNormalVariety k sX := hΔ.isNormalVariety
  obtain ⟨n₀, K₀, hK₀, hc₀⟩ := hΔ.exists_isCanonicalDivisor
  have hK₂ : IsCartierCombination (Divisor.toRDivisor K + Δ) :=
    (MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor sX hX hK₀
      hD.2.1).isCartierCombination_toRDivisor_add hc₀
  have hroundT : ∀ P : Mori.PrimeDivisor X, Δ.coeff P = 1 → P = T := by
    intro P hP
    have h1 := DivisorWithCoeffs.coeff_roundDown Δ P
    rw [hΔT, hP] at h1
    by_contra hne
    have h2 : DivisorWithCoeffs.coeff (Finsupp.single T (1 : ℤ) : Divisor X) P = 0 := by
      rw [DivisorWithCoeffs.coeff_apply]
      exact Finsupp.single_eq_of_ne hne
    rw [h2] at h1
    simp at h1
  have hfloor : ∀ P : Mori.PrimeDivisor X, Δ.coeff P = 1 → D.coeff P = 1 := by
    intro P hP
    rw [hroundT P hP]
    exact hDT
  have hfloor' : ∀ E ∈ (DivisorWithCoeffs.roundDown Δ).support, D.coeff E = 1 := by
    intro E hE
    rw [hΔT] at hE
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hE)]
    exact hDT
  have hdlt0 := IsDivisoriallyLogTerminal.one_sub_smul_add_smul hD hΔ hK₂ hfloor hε0 hε1
  have hfl0 := IsBoundary.roundDown_smul_add_smul hDb hΔb hfloor' hε0 hε1
  rw [hΔT] at hfl0
  have hsupp := coeff_one_sub_smul_add_smul_ne_zero_iff hDb hΔb hDΔ hε0 hε1
  have hΘG : ∀ P : Mori.PrimeDivisor X, ((1 - ε) • D + ε • Δ).coeff P ≠ 0 →
      (τ j).G.coeff P ≠ 0 := by
    intro P hP
    rw [hG]
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf]
    have : P ∈ Δ.support := Finsupp.mem_support_iff.2 ((hsupp P).1 hP)
    simp [this]
  have hG' : (τ j).G = MMP.Intersection.reducedDivisor ((1 - ε) • D + ε • Δ) := by
    rw [hG]
    refine Finsupp.ext fun P => ?_
    have e1 := MMP.Intersection.coeff_reducedDivisorOf Δ.support P
    have e2 := MMP.Intersection.coeff_reducedDivisorOf ((1 - ε) • D + ε • Δ).support P
    have h3 : P ∈ ((1 - ε) • D + ε • Δ).support ↔ P ∈ Δ.support :=
      Finsupp.mem_support_iff.trans ((hsupp P).trans Finsupp.mem_support_iff.symm)
    unfold MMP.Intersection.reducedDivisor
    change (MMP.Intersection.reducedDivisorOf Δ.support).coeff P =
      (MMP.Intersection.reducedDivisorOf ((1 - ε) • D + ε • Δ).support).coeff P
    rw [e1, e2]
    simp only [h3]
  refine ⟨hA.isDivisoriallyLogTerminal_add_sum_smul hdlt0 j hG' hiso hs0 hs1, ?_⟩
  rw [hA.roundDown_add_sum_smul j hΘG hs0 hs1, hfl0]

end MMP.BCHM

end
