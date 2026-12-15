module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalEffectiveFixed
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Stable base loci on a model with an exceptional excess

Let `g : Y ⟶ Z` be a proper birational morphism of normal varieties over a field `k` and
`π_Z : Z ⟶ U` a morphism, and put `π_Y = π_Z ∘ g`. Let `K_Z + Θ_Z` be an `ℝ`-Cartier divisor on
`Z` and suppose `K_Y + Θ_Y = g^*(K_Z + Θ_Z) + E` on `Y`, where `E ≥ 0`, every component of `E` is
exceptional over `Z`, and every prime divisor of `Y` exceptional over `Z` is a component of `E`.
If `K_Z + Θ_Z ∼_{ℝ,U} D_Z` and `K_Y + Θ_Y ∼_{ℝ,U} D_Y`, then every prime divisor of `Y`
exceptional over `Z` lies in the stable base locus `𝐁(D_Y/U)`, and for every prime divisor `P` of
`Z` contained in `𝐁(D_Z/U)` the strict transform `g⁻¹_* P` lies in `𝐁(D_Y/U)`.

Every member `C` of `|D_Y/U|_ℝ` satisfies `C ≥ E`, since `E` is fixed in
`|(g^*(K_Z + Θ_Z) + E)/U|_ℝ`; and `g_* C` is a member of `|D_Z/U|_ℝ`, whose coefficient along `P`
is that of `C` along `g⁻¹_* P`.

## Main results

* `Mori.RDivisor.le_stableBaseLocusOver_of_isRCartierPullback_add_exceptional`: the exceptional
  primes and the strict transforms of the primes in `𝐁(D_Z/U)` lie in `𝐁(D_Y/U)`.

## Implementation notes

The pull-back `g^*(K_Z + Θ_Z)` is an `ℝ`-divisor `G` on `Y` with
`Flips.IsRCartierPullback g (K_Z + Θ_Z) G`, which also records that `K_Z + Θ_Z` is `ℝ`-Cartier. A
prime divisor of `Y` is `g`-exceptional in the sense of `Flips.IsExceptionalPrimeDivisor`, and the
components of `E` are the prime divisors in its support. Containment of a prime divisor `P` in a
stable base locus is `P.idealSheaf.support ≤ stableBaseLocusOver π D` in
`TopologicalSpace.Closeds`.

The strict transform `g⁻¹_* P` of a prime divisor `P` of `Z` is the prime divisor `Q` of `Y` whose
push-forward `g_* Q` (`Mori.RationalMap.transformPrimeDivisor` along `g`) is `P`; as `g` is
birational there is exactly one such `Q`, so the second assertion is stated for every `Q` with
`g_* Q = P`.

[BCHM] takes `π_Z` and `g` projective. The argument uses only that `g` is proper and no property of
`π_Z` or of `U`, so `g` is assumed proper, `π_Z` is an arbitrary morphism and `U` an arbitrary
scheme. The divisors `K_Z`, `K_Y` enter only through `K_Z + Θ_Z` and `K_Y + Θ_Y`, so no hypothesis
that they are canonical divisors is needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof that Theorems A and B in dimension `n` imply Theorem C in
  dimension `n`
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

open MMP.Mori MMP.Flips

section Aux

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_symm {π : X ⟶ U} {A B : RDivisor X} (h : RLinearlyEquivalentOver π A B) :
    RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_trans {π : X ⟶ U} {A B C : RDivisor X}
    (h1 : RLinearlyEquivalentOver π A B) (h2 : RLinearlyEquivalentOver π B C) :
    RLinearlyEquivalentOver π A C := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← sub_add_sub_cancel A B C, h1, h2]
    abel

end Aux

private theorem transformDivisor_nonneg'' {k : Type u} [Field k] {W Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) {E : RDivisor W} (hE : 0 ≤ E) :
    0 ≤ RationalMap.transformDivisor (X := W) q.toRationalMap E := by
  rw [Finsupp.le_def]
  intro P
  obtain ⟨E', -, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hY hW hq P
  rw [htr]
  exact (Finsupp.le_def.1 hE) E'

/-- **Stable base loci on a model with an exceptional excess.** Let `g : Y ⟶ Z` be a proper
birational morphism of normal varieties over `k`, `π_Z : Z ⟶ U` a morphism, `G = g^*(K_Z + Θ_Z)`
the pull-back of the `ℝ`-Cartier divisor `K_Z + Θ_Z`, and `K_Y + Θ_Y = G + E` with `E ≥ 0`, whose
components are exactly the prime divisors of `Y` exceptional over `Z`. If
`K_Z + Θ_Z ∼_{ℝ,U} D_Z` along `π_Z` and `K_Y + Θ_Y ∼_{ℝ,U} D_Y` along `π_Z ∘ g`, then every prime
divisor of `Y` exceptional over `Z` is contained in `𝐁(D_Y/U)`, and every prime divisor `Q` of `Y`
whose push-forward `g_* Q` is a prime divisor `P ⊆ 𝐁(D_Z/U)` is contained in `𝐁(D_Y/U)`. -/
@[mmp "lem_bsl_b_to_c_base_locus_transfer"]
public theorem le_stableBaseLocusOver_of_isRCartierPullback_add_exceptional
    {k : Type u} [Field k] {Y Z U : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)}
    [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    (hZ : IsNormalVariety k sZ) {g : Y ⟶ Z} [IsProper g] (hY : IsNormalVariety k (g ≫ sZ))
    (hg : IsBirationalMorphism g) (πZ : Z ⟶ U)
    {KZ : Divisor Z} {ΘZ : RDivisor Z} {KY : Divisor Y} {ΘY G E : RDivisor Y}
    (hG : IsRCartierPullback g (Divisor.toRDivisor KZ + ΘZ) G)
    (hKY : Divisor.toRDivisor KY + ΘY = G + E) (hE : 0 ≤ E)
    (hEexc : ∀ Q ∈ E.support, IsExceptionalPrimeDivisor sZ g Q)
    (hexcE : ∀ Q : PrimeDivisor Y, IsExceptionalPrimeDivisor sZ g Q → Q ∈ E.support)
    {DZ : RDivisor Z} {DY : RDivisor Y}
    (hDZ : RLinearlyEquivalentOver πZ (Divisor.toRDivisor KZ + ΘZ) DZ)
    (hDY : RLinearlyEquivalentOver (g ≫ πZ) (Divisor.toRDivisor KY + ΘY) DY) :
    (∀ Q : PrimeDivisor Y, IsExceptionalPrimeDivisor sZ g Q →
        Q.idealSheaf.support ≤ stableBaseLocusOver (g ≫ πZ) DY) ∧
      ∀ (P : PrimeDivisor Z) (Q : PrimeDivisor Y),
        P.idealSheaf.support ≤ stableBaseLocusOver πZ DZ →
        RationalMap.transformPrimeDivisor (X := Y) g.toRationalMap Q = some P →
        Q.idealSheaf.support ≤ stableBaseLocusOver (g ≫ πZ) DY := by
  classical
  have hmem : ∀ C ∈ realLinearSystemOver (g ≫ πZ) DY,
      C ∈ realLinearSystemOver (g ≫ πZ) (G + E) := by
    intro C hC
    refine ⟨hC.1, ?_⟩
    have h2 := rLE_trans hC.2 (rLE_symm hDY)
    rwa [hKY] at h2
  have hEC : ∀ C ∈ realLinearSystemOver (g ≫ πZ) DY, E ≤ C := fun C hC =>
    le_of_mem_realLinearSystemOver hZ hY hg πZ hG hE hEexc (hmem C hC)
  have hsupp : ∀ (Q : PrimeDivisor Y) (C : RDivisor Y), C Q ≠ 0 →
      Q.idealSheaf.support ≤ DivisorWithCoeffs.supp C := fun Q C h =>
    DivisorWithCoeffs.support_subset_supp h
  refine ⟨fun Q hQ => le_iInf₂ fun C hC => hsupp Q C ?_, fun P Q hP hQ => ?_⟩
  · have hQE : E Q ≠ 0 := Finsupp.mem_support_iff.1 (hexcE Q hQ)
    have h1 : 0 < E Q := lt_of_le_of_ne (hE Q) (Ne.symm hQE)
    exact (lt_of_lt_of_le h1 (hEC C hC Q)).ne'
  · refine le_iInf₂ fun C hC => ?_
    have hCl := (hmem C hC).2
    have hpush := RLinearlyEquivalentOver.transformDivisor hZ hY hg hCl
    have hEzero : RationalMap.transformDivisor (X := Y) g.toRationalMap E = 0 := by
      rw [← Finsupp.sum_single E, Finsupp.sum, map_sum]
      exact Finset.sum_eq_zero fun Q' hQ' =>
        RationalMap.transformDivisor_single_of_eq_none
          (Helpers_lem_bqp_exceptional_contracted.transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor'
            sZ hZ g (hEexc Q' hQ')) _
    rw [map_add, transformDivisor_of_isRCartierPullback hZ hY hg hG, hEzero,
      add_zero] at hpush
    have hCZ : RationalMap.transformDivisor (X := Y) g.toRationalMap C ∈
        realLinearSystemOver πZ DZ :=
      ⟨transformDivisor_nonneg'' hZ hY hg hC.1, rLE_trans hpush hDZ⟩
    have hPC : P.idealSheaf.support ≤
        DivisorWithCoeffs.supp (RationalMap.transformDivisor (X := Y) g.toRationalMap C) :=
      hP.trans (iInf₂_le _ hCZ)
    obtain ⟨F, -, -, htr⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hZ hY hg P
    have hFQ : F = Q := by
      have h1 := htr (R := ℕ) (Finsupp.single Q 1)
      rw [RationalMap.transformDivisor_single, hQ] at h1
      by_contra hne
      simp [Finsupp.single_apply, hne] at h1
    have hgp : P.genericPoint ∈ P.idealSheaf.support := by
      change P.genericPoint ∈ (P.support : Set Z)
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    obtain ⟨E', hE', hxE'⟩ := DivisorWithCoeffs.mem_supp_iff.1 (hPC hgp)
    have hEP : P = E' :=
      AlgebraicGeometry.PrimeDivisor.genericPoint_injective
        (MMP.Mori.PrimeDivisor.eq_genericPoint_of_mem_support E' hxE' P.coheight_genericPoint)
    subst hEP
    subst hFQ
    refine hsupp F C ?_
    have := htr C
    rw [DivisorWithCoeffs.coeff_apply] at hE'
    rwa [this] at hE'

end MMP.Mori.RDivisor
