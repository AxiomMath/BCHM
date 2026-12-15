module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.EnlargeCoordinates
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalPolytopeTranslate

/-!
# Coordinates for the polytope of log canonical boundaries

This file considers a normal quasi-projective variety `X` over a field `k` of characteristic zero,
with structure morphism `sX : X ⟶ Spec k`, a canonical divisor `K` of `X` of dimension `n`, a
`ℚ`-divisor `A`, and `ℚ`-divisors `D₀` and `D : Fin p → QDivisor X` spanning the rational affine
subspace `V = {D₀ + ∑ i, t i • D i | t : Fin p → ℝ}` of the `ℝ`-divisors on `X`. The set
`logCanonicalBoundaries sX n K A V` consists of the `ℝ`-divisors `Δ = A + B` with `B ∈ V`, `B`
effective and `(X, Δ)` log canonical. It is a rational polytope with respect to a finite family of
distinct prime divisors `E : Fin r → PrimeDivisor X` containing every component of `A`, of `D₀` and
of each `D i`: every element of the set is supported on the range of `E`, and the set of the
coefficient vectors `fun i => Δ.coeff (E i)` in `Fin r → ℝ` of its elements `Δ` is a rational
polytope.

## Main results

* `BCHM.exists_coeff_isRationalPolytope_logCanonicalBoundaries`: the set
  `logCanonicalBoundaries sX n K A V` is a rational polytope with respect to some injective family
  of prime divisors `E : Fin r → PrimeDivisor X` containing every component of `A`, `D₀` and each
  `D i`.

## Implementation notes

A finite set of prime divisors is an injective family `E : Fin r → PrimeDivisor X`, matching
`Mori.RDivisor.IsRationalPolytope`, and containing every component of a divisor `D` is stated on
coefficients: every prime divisor `Γ` with `D.coeff Γ ≠ 0` lies in the range of `E`. Log canonicity
is computed with a fixed canonical divisor `K` of `X` of dimension `n`, matching
`BCHM.logCanonicalBoundaries`. [BCHM] assumes `X` projective over `ℂ` and `A ≥ 0`; only
quasi-projectivity over a field of characteristic zero is used, and the hypothesis `A ≥ 0` is not
needed, since log canonicity bounds the coefficients of `A + B` for every `A`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- For a normal quasi-projective variety `X` with structure morphism `sX : X ⟶ Spec k` over a
field `k` of characteristic zero, `ℚ`-divisors `D₀`, `D : Fin p → QDivisor X` and `A` with
`V = {D₀ + ∑ i, t i • D i | t : Fin p → ℝ}`, and a canonical divisor `K` of `X` of dimension `n`,
there is an injective family of prime divisors `E : Fin r → PrimeDivisor X` whose range contains
every component of `A`, of `D₀` and of each `D i`, such that every
`Δ ∈ logCanonicalBoundaries sX n K A V` is supported on the range of `E` and the image of
`logCanonicalBoundaries sX n K A V` under `Δ ↦ fun i => Δ.coeff (E i)` is a rational polytope. -/
@[mmp "lem_bcv_poly_coordinates_setup"]
public theorem exists_coeff_isRationalPolytope_logCanonicalBoundaries {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hXq : Mori.IsQuasiProjectiveVariety k sX)
    {p : ℕ} (D₀ : QDivisor X) (D : Fin p → QDivisor X) {V : Set (RDivisor X)}
    (hV : V = Set.range fun t : Fin p → ℝ =>
      QDivisor.toRDivisor D₀ + ∑ i, t i • QDivisor.toRDivisor (D i))
    (n : ℕ) (K : Divisor X) (A : QDivisor X) :
    ∃ (r : ℕ) (E : Fin r → Mori.PrimeDivisor X), Function.Injective E ∧
      (∀ Γ, A.coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
      (∀ Γ, D₀.coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
      (∀ i Γ, (D i).coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V, ∀ Γ,
        Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E) ∧
      MMP.IsRationalPolytope ((fun Δ : RDivisor X => fun i => Δ.coeff (E i)) ''
        logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V) := by
  classical
  obtain ⟨r₁, E₁, -, hcov, hpoly⟩ :=
    RDivisor.IsRationalAffineSubspace.isRationalPolytope_logCanonicalBoundaries hXq
      ⟨p, D₀, D, hV⟩ n K A
  let S : Finset (Mori.PrimeDivisor X) :=
    Finset.univ.image E₁ ∪ A.support ∪ D₀.support ∪ Finset.univ.biUnion fun i => (D i).support
  let E : Fin S.card → Mori.PrimeDivisor X := fun i => ((S.equivFin).symm i : S)
  have hrange : Set.range E = (S : Set (Mori.PrimeDivisor X)) := by
    ext Γ
    constructor
    · rintro ⟨i, rfl⟩
      exact ((S.equivFin).symm i).2
    · intro hΓ
      exact ⟨S.equivFin ⟨Γ, hΓ⟩, by simp [E]⟩
  have hmem : ∀ Γ, Γ ∈ S ↔ Γ ∈ Set.range E := fun Γ => by
    rw [hrange]; rfl
  have hsub : Set.range E₁ ⊆ Set.range E := by
    rintro _ ⟨i, rfl⟩
    rw [← hmem]
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    left; left; left
    exact ⟨i, rfl⟩
  refine ⟨S.card, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j h => (S.equivFin).symm.injective (Subtype.ext h)
  · intro Γ hΓ
    rw [← hmem]
    simp only [S, Finset.mem_union]
    left; left; right
    exact Finsupp.mem_support_iff.mpr hΓ
  · intro Γ hΓ
    rw [← hmem]
    simp only [S, Finset.mem_union]
    left; right
    exact Finsupp.mem_support_iff.mpr hΓ
  · intro i Γ hΓ
    rw [← hmem]
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    right
    exact ⟨i, Finsupp.mem_support_iff.mpr hΓ⟩
  · exact fun Δ hΔ Γ hne => hsub (hcov Δ hΔ Γ hne)
  · exact RDivisor.isRationalPolytope_coeff_image_of_range_subset hsub hcov hpoly

end MMP.BCHM
