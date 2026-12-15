module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RationalOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealRationalSupports
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedDecomposition

/-!
# Decomposing a big `ℚ`-divisor away from its augmented base locus

Let `π : X ⟶ U` be a projective morphism of normal complex varieties with `U` quasi-projective,
and let `A` be a `ℚ`-divisor on `X` which is big over `U`. Given finitely many subsets
`Z₁, …, Z_r` of `X`, none contained in the augmented base locus `𝐁₊(A/U)`, there are a `π`-ample
`ℚ`-Cartier `ℚ`-divisor `C` and an effective `ℚ`-divisor `D` with `A ∼_{ℚ,U} C + D` and no `Z_j`
contained in `Supp D`.

For a big `ℝ`-divisor `A`, `RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp`
gives a `π`-ample `ℚ`-Cartier `ℚ`-divisor `C` and an effective `ℝ`-divisor `D₀ ∈ |(A - C)/U|_ℝ`
with no `Z_j` contained in `Supp D₀`. When `A` is a `ℚ`-divisor, so is `A - C`, and `D₀` can be
replaced by a `ℚ`-divisor `D ∈ |(A - C)/U|_ℚ` with `Supp D = Supp D₀`.

## Main results

* `RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp_of_qDivisor`: for a
  `ℚ`-divisor `A` big over `U` and finitely many subsets `Z_j` of `X` none contained in `𝐁₊(A/U)`,
  there are a `π`-ample `ℚ`-Cartier `ℚ`-divisor `C` and an effective `ℚ`-divisor `D` with
  `A ∼_{ℚ,U} C + D` and no `Z_j` contained in `Supp D`.

## Implementation notes

Varieties are over `ℂ`, so `X` and `U` are objects of `Scheme.{0}`. The variety `X` is
`IsVariety ℂ sX`, with normality, local Noetherianity, quasi-compactness and irreducibility as
instances. The base `U` is `IsQuasiProjectiveVariety ℂ sU` and normal, and `π` is a morphism over
`ℂ`. Projectivity of `π` is part of `RDivisor.IsBigOver`. Bigness, the augmented base locus and
`ℚ`-linear equivalence over `U` are defined for `ℝ`-divisors, and are applied to the `ℚ`-divisors
`A`, `C`, `D` through `QDivisor.toRDivisor`.

[BCHM] takes `Z₁, …, Z_r` to be irreducible closed subsets of `X`, whereas
`RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp_of_qDivisor` takes an
arbitrary finite family `Z : ι → Set X`. This is no loss of generality: for a closed subset `F` of
`X`, such as `𝐁₊(A/U)` or `Supp D`, a subset `W` of `X` is not contained in `F` if and only if some
point of `W` is not, and the closure of a point is an irreducible closed subset of `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.5][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- **Decomposition of a `ℚ`-divisor away from the augmented base locus.** Let `π : X ⟶ U` be a
morphism over `ℂ` from a normal complex variety `X` to a normal quasi-projective complex variety
`U`, and `A` a `ℚ`-divisor on `X` big over `U` (in particular `π` is projective). If `Z_j`
(`j ∈ ι`, finite) are subsets of `X` none contained in `𝐁₊(A/U)`, then there are a `π`-ample
`ℚ`-Cartier `ℚ`-divisor `C` and a `ℚ`-divisor `D ≥ 0` with `A ∼_{ℚ,U} C + D` and no `Z_j`
contained in `Supp D`. -/
@[mmp "lem_bpr_augmented_base_locus_decomposition_rational"]
public theorem IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp_of_qDivisor
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] [IrreducibleSpace X] (hX : IsVariety ℂ sX)
    (hU : IsQuasiProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {A : QDivisor X} (hA : (QDivisor.toRDivisor A).IsBigOver π) {ι : Type*} [Finite ι]
    {Z : ι → Set X}
    (hZ : ∀ j, ¬ Z j ⊆ (augmentedBaseLocusOver π (QDivisor.toRDivisor A) : Set X)) :
    ∃ C : QDivisor X, C.IsQCartier ∧ MMP.Flips.IsRelativelyAmple π (QDivisor.toRDivisor C) ∧
      ∃ D : QDivisor X, 0 ≤ D ∧
        (QDivisor.toRDivisor A).QLinearlyEquivalentOver π
          (QDivisor.toRDivisor C + QDivisor.toRDivisor D) ∧
        ∀ j, ¬ Z j ⊆ (D.supp : Set X) := by
  obtain ⟨C, hCc, hCa, D₀, hD₀, hAeq, hZ'⟩ :=
    IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp hX hU hπ hA hZ
  have hsub : QDivisor.toRDivisor (A - C) = QDivisor.toRDivisor A - QDivisor.toRDivisor C := by
    refine Finsupp.ext fun P => ?_
    change (((A - C) P : ℚ) : ℝ) = ((A P : ℚ) : ℝ) - ((C P : ℚ) : ℝ)
    simp
  have hmem : D₀ ∈ realLinearSystemOver π (QDivisor.toRDivisor (A - C)) := by
    refine ⟨hD₀, ?_⟩
    obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := hAeq
    refine ⟨k, l, fun i => - r i, φ, fun j => - s j, L, hL, ?_⟩
    have : D₀ - QDivisor.toRDivisor (A - C) =
        -(QDivisor.toRDivisor A - (QDivisor.toRDivisor C + D₀)) := by
      rw [hsub]; abel
    rw [this, heq]
    simp only [neg_smul, Finset.sum_neg_distrib]
    abel
  obtain ⟨D, ⟨hD0, hDeq⟩, hsupp⟩ := QDivisor.exists_mem_rationalLinearSystemOver_support_eq π
    (A - C) hmem
  refine ⟨C, hCc, hCa, D, hD0, ?_, ?_⟩
  · obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := hDeq
    refine ⟨k, l, fun i => - r i, φ, fun j => - s j, L, hL, ?_⟩
    have : QDivisor.toRDivisor A - (QDivisor.toRDivisor C + QDivisor.toRDivisor D) =
        -(QDivisor.toRDivisor D - QDivisor.toRDivisor (A - C)) := by
      rw [hsub]; abel
    rw [this, heq]
    simp only [Rat.cast_neg, neg_smul, Finset.sum_neg_distrib]
    abel
  · intro j hj
    apply hZ' j
    intro x hx
    obtain ⟨P, hP, hxP⟩ := DivisorWithCoeffs.mem_supp_iff.mp (hj hx)
    refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, ?_, hxP⟩
    have h1 : P ∈ D.support := by
      rw [Finsupp.mem_support_iff]; exact hP
    rw [hsupp, Finsupp.mem_support_iff] at h1
    exact h1

end MMP.Mori.RDivisor

end
