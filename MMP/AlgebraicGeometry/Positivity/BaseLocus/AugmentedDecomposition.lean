module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Ample.EffectiveAvoidingPoints
public import MMP.AlgebraicGeometry.Positivity.Big.BigGivenAmplePlusEffective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealMemberAvoidingPoints
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
# Decomposing a big divisor away from its augmented base locus

Let `π : X ⟶ U` be a projective morphism of normal complex varieties with `U` quasi-projective,
and let `A` be an `ℝ`-divisor on `X` which is big over `U`. Given finitely many subsets
`Z₁, …, Z_r` of `X`, none contained in the augmented base locus `𝐁₊(A/U)`, there are a `π`-ample
`ℚ`-Cartier `ℚ`-divisor `C` and an effective `ℝ`-divisor `D` with `A ∼_{ℝ,U} C + D` and no `Z_j`
contained in `Supp D`.

## Main results

* `Mori.RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp`: the
  decomposition `A ∼_{ℝ,U} C + D` with `C` `π`-ample and `Supp D` containing no `Z_j`.

## Implementation notes

Varieties are over `ℂ`, so `X` and `U` are objects of `Scheme.{0}` with structure morphisms
`sX : X ⟶ Spec ℂ` and `sU : U ⟶ Spec ℂ`. The variety `X` satisfies `Mori.IsVariety ℂ sX`, with
normality, local Noetherianity, quasi-compactness and irreducibility as instances, since
`Mori.RDivisor X` and `Mori.RDivisor.IsBigOver` take them as typeclass arguments. The base `U`
satisfies `Mori.IsQuasiProjectiveVariety ℂ sU` and is normal, and `π` is a morphism over `ℂ`, that
is `π ≫ sU = sX`. Projectivity of `π` is part of `Mori.RDivisor.IsBigOver`. The `ℚ`-divisor `C` is
`π`-ample in the sense of `Flips.IsRelativelyAmple` applied to `Mori.QDivisor.toRDivisor C`.

[BCHM] takes `Z₁, …, Z_r` to be irreducible closed subsets of `X`, whereas
`Mori.RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp` takes an arbitrary
finite family `Z : ι → Set X`. For a closed subset `F` of `X`, such as `𝐁₊(A/U)` or `Supp D`, a
subset `Z` is not contained in `F` if and only if some `ζ ∈ Z` lies outside `F`, if and only if the
irreducible closed set `closure {ζ}` is not contained in `F`. Hence the decomposition for finitely
many arbitrary subsets is equivalent to the decomposition for finitely many irreducible closed
subsets.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.5
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

section Helpers

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The `ℝ`-subspace of divisors that are `ℝ`-linearly equivalent to `0` over `U`. -/
private def relSubOver (π : X ⟶ U) : Submodule ℝ (RDivisor X) where
  carrier := {E | ∃ (k l : ℕ) (r : Fin k → ℝ) (φ : Fin k → (RationalFunctions X)ˣ)
    (s : Fin l → ℝ) (L : Fin l → Divisor X),
    (∀ j, (L j).IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty ((L j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
    E = ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) +
      ∑ j, s j • Divisor.toRDivisor (L j)}
  zero_mem' := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  add_mem' := by
    rintro E E' ⟨k₁, l₁, r₁, φ₁, s₁, L₁, h₁, e₁⟩ ⟨k₂, l₂, r₂, φ₂, s₂, L₂, h₂, e₂⟩
    refine ⟨k₁ + k₂, l₁ + l₂, Fin.append r₁ r₂, Fin.append φ₁ φ₂, Fin.append s₁ s₂,
      Fin.append L₁ L₂, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simpa only [Fin.append_left] using h₁ a
      · simpa only [Fin.append_right] using h₂ b
    · rw [e₁, e₂, Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      abel
  smul_mem' := by
    rintro c E ⟨k, l, r, φ, s, L, h, e⟩
    refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, h, ?_⟩
    rw [e, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp only [smul_eq_mul, mul_smul]

private theorem rle_iff {π : X ⟶ U} {D D' : RDivisor X} :
    RLinearlyEquivalentOver π D D' ↔ D - D' ∈ relSubOver π := Iff.rfl

private theorem toR_qsmul (q : ℚ) (D : QDivisor X) :
    QDivisor.toRDivisor (q • D) = (q : ℝ) • QDivisor.toRDivisor D := by
  refine Finsupp.ext fun P => ?_
  change (((q • D) P : ℚ) : ℝ) = (q : ℝ) * ((D P : ℚ) : ℝ)
  simp

private theorem toR_toQ (D : Divisor X) :
    QDivisor.toRDivisor (Divisor.toQDivisor D) = Divisor.toRDivisor D := by
  refine Finsupp.ext fun P => ?_
  change (((D P : ℤ) : ℚ) : ℝ) = ((D P : ℤ) : ℝ)
  simp

/-- A positive rational multiple of a `π`-ample Cartier divisor is a `π`-ample `ℚ`-Cartier
`ℚ`-divisor. -/
private theorem exists_qdivisor_of_isRelativelyAmpleCartier {π : X ⟶ U} {H : Divisor X}
    (hH : MMP.Flips.IsRelativelyAmpleCartier π H) {q : ℚ} (hq : 0 < q) :
    ∃ C : QDivisor X, C.IsQCartier ∧ MMP.Flips.IsRelativelyAmple π (QDivisor.toRDivisor C) ∧
      QDivisor.toRDivisor C = (q : ℝ) • Divisor.toRDivisor H := by
  have hC : QDivisor.toRDivisor (q • Divisor.toQDivisor H) = (q : ℝ) • Divisor.toRDivisor H := by
    rw [toR_qsmul, toR_toQ]
  refine ⟨q • Divisor.toQDivisor H, ?_, ?_, hC⟩
  · refine MMP.Flips.QDivisor.isQCartier_of_isCartierCombination ?_
    rw [hC]
    exact ⟨1, fun _ => (q : ℝ), fun _ => H, fun _ => hH.1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  · rw [hC]
    exact ⟨1, fun _ => (q : ℝ), fun _ => H, le_rfl, fun _ => Rat.cast_pos.2 hq, fun _ => hH,
      by simp⟩

/-- A point outside the stable base locus lies outside the support of some member of the real
linear system. -/
private theorem exists_mem_realLinearSystemOver_not_mem_supp {π : X ⟶ U} {M : RDivisor X} {ζ : X}
    (h : ζ ∉ (stableBaseLocusOver π M : Set X)) :
    ∃ D ∈ realLinearSystemOver π M, ζ ∉ (D.supp : Set X) := by
  by_contra hc
  push Not at hc
  apply h
  simp only [stableBaseLocusOver, TopologicalSpace.Closeds.coe_iInf, Set.mem_iInter]
  exact fun C hC => hc C hC

/-- A point outside the augmented base locus lies outside the stable base locus of `M - A'` for
some `π`-ample `A'`. -/
private theorem exists_isRelativelyAmple_not_mem_stableBaseLocusOver {π : X ⟶ U} {M : RDivisor X}
    {ζ : X} (h : ζ ∉ (augmentedBaseLocusOver π M : Set X)) :
    ∃ A' : RDivisor X, MMP.Flips.IsRelativelyAmple π A' ∧
      ζ ∉ (stableBaseLocusOver π (M - A') : Set X) := by
  by_contra hc
  push Not at hc
  apply h
  simp only [augmentedBaseLocusOver, TopologicalSpace.Closeds.coe_iInf, Set.mem_iInter]
  exact fun A' hA' => hc A' hA'

private theorem notMem_supp_add {D E : RDivisor X} {ζ : X} (hD : ζ ∉ (D.supp : Set X))
    (hE : ζ ∉ (E.supp : Set X)) : ζ ∉ ((D + E).supp : Set X) := by
  intro h
  obtain ⟨P, hP, hζP⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  rw [DivisorWithCoeffs.coeff_add] at hP
  have hP' : D.coeff P ≠ 0 ∨ E.coeff P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP (by rw [hcon.1, hcon.2, add_zero])
  rcases hP' with h' | h'
  · exact hD (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, h', hζP⟩)
  · exact hE (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, h', hζP⟩)

end Helpers

/-- **Decomposition away from the augmented base locus.** Let `π : X ⟶ U` be a morphism over `ℂ`
from a normal complex variety `X` to a normal quasi-projective complex variety `U`, and `A` an
`ℝ`-divisor on `X` big over `U` (in particular `π` is projective). If `Z_j` (`j ∈ ι`, finite) are
subsets of `X` none contained in `𝐁₊(A/U)`, then there are a `π`-ample `ℚ`-Cartier `ℚ`-divisor
`C` and an `ℝ`-divisor `D ≥ 0` with `A ∼_{ℝ,U} C + D` and no `Z_j` contained in `Supp D`. -/
@[mmp "lem_bpr_augmented_base_locus_decomposition"]
public theorem IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] [IrreducibleSpace X] (hX : IsVariety ℂ sX)
    (hU : IsQuasiProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {A : RDivisor X} (hA : A.IsBigOver π) {ι : Type*} [Finite ι] {Z : ι → Set X}
    (hZ : ∀ j, ¬ Z j ⊆ (augmentedBaseLocusOver π A : Set X)) :
    ∃ C : QDivisor X, C.IsQCartier ∧ MMP.Flips.IsRelativelyAmple π (QDivisor.toRDivisor C) ∧
      ∃ D : RDivisor X, 0 ≤ D ∧ A.RLinearlyEquivalentOver π (QDivisor.toRDivisor C + D) ∧
        ∀ j, ¬ Z j ⊆ (D.supp : Set X) := by
  classical
  have hXn : IsNormalVariety ℂ sX := ⟨hX, inferInstance⟩
  have hUv : IsVariety ℂ sU := hU.toIsVariety
  have hUn : IsNormalVariety ℂ sU := ⟨hUv, inferInstance⟩
  haveI : IsProper π := AlgebraicGeometry.IsProjective.isProper hA.1
  haveI : QuasiCompact sX := hX.toQuasiCompact
  haveI : LocallyOfFiniteType sU := inferInstance
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety ℂ sU := hU
  obtain ⟨H₀, hH₀⟩ := (MMP.Flips.relativelyAmple_basics sX sU hXn hUn π hπ).1 hA.1
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨ε, hε, B, hB, hAB⟩ :=
      IsBigOver.exists_rLinearlyEquivalentOver_smul_add sU hA hH₀
    obtain ⟨C, hCc, hCa, hCeq⟩ := exists_qdivisor_of_isRelativelyAmpleCartier hH₀ hε
    refine ⟨C, hCc, hCa, B, hB, ?_, fun j => isEmptyElim j⟩
    rw [hCeq]
    exact hAB
  · choose ζ hζZ hζ using fun j => Set.not_subset.1 (hZ j)
    choose A' hA'a hA'ζ using fun j =>
      exists_isRelativelyAmple_not_mem_stableBaseLocusOver (hζ j)
    choose D hD hDζ using fun j => exists_mem_realLinearSystemOver_not_mem_supp (hA'ζ j)
    have hH₀c : MMP.Flips.IsCartierCombination (Divisor.toRDivisor H₀) :=
      ⟨1, fun _ => 1, fun _ => H₀, fun _ => hH₀.1, by
        simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
    choose δ hδ hδa using fun j =>
      MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX sU hXn hUn π hπ (hA'a j)
        (fun _ : Unit => Divisor.toRDivisor H₀) (fun _ => hH₀c)
    obtain ⟨q, hq0, hqδ⟩ : ∃ q : ℚ, 0 < q ∧ ∀ j, (q : ℝ) < δ j := by
      have h : ∀ᶠ x in nhds (0 : ℝ), ∀ j, x < δ j :=
        Filter.eventually_all.2 fun j => gt_mem_nhds (hδ j)
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr
      exact ⟨q, by exact_mod_cast hq1, hball (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by exact_mod_cast hq1)]
        exact hq2)⟩
    obtain ⟨C, hCc, hCa, hCeq⟩ := exists_qdivisor_of_isRelativelyAmpleCartier hH₀ hq0
    have hamp : ∀ j, MMP.Flips.IsRelativelyAmple π (A' j - QDivisor.toRDivisor C) := fun j => by
      have h := hδa j (fun _ => -(q : ℝ)) (fun _ => by
        rw [abs_neg, abs_of_pos (by exact_mod_cast hq0)]
        exact hqδ j)
      rw [hCeq, sub_eq_add_neg]
      simpa [neg_smul] using h
    choose E hE0 hEr hEd using fun j =>
      MMP.Flips.IsRelativelyAmple.exists_nonneg_rLinearlyEquivalentOver_disjoint_supp hU (hamp j)
        (Set.finite_range ζ)
    have hG : ∀ j, D j + E j ∈ realLinearSystemOver π (A - QDivisor.toRDivisor C) := fun j => by
      refine ⟨add_nonneg (hD j).1 (hE0 j), ?_⟩
      rw [rle_iff]
      have e : D j + E j - (A - QDivisor.toRDivisor C) =
          (D j - (A - A' j)) + (E j - (A' j - QDivisor.toRDivisor C)) := by abel
      rw [e]
      exact add_mem (rle_iff.1 (hD j).2) (rle_iff.1 (hEr j))
    have hGζ : ∀ j, ζ j ∉ ((D j + E j).supp : Set X) := fun j =>
      notMem_supp_add (hDζ j) (fun h => Set.disjoint_left.1 (hEd j) ⟨j, rfl⟩ h)
    obtain ⟨D', hD'mem, hD'ζ⟩ := exists_mem_realLinearSystemOver_forall_notMem_supp hU hA.1
      (A - QDivisor.toRDivisor C) ζ (fun j => D j + E j) hG hGζ
    refine ⟨C, hCc, hCa, D', hD'mem.1, ?_, fun j hsub => hD'ζ j (hsub (hζZ j))⟩
    rw [rle_iff]
    have e : A - (QDivisor.toRDivisor C + D') = -(D' - (A - QDivisor.toRDivisor C)) := by abel
    rw [e]
    exact neg_mem (rle_iff.1 hD'mem.2)

end MMP.Mori.RDivisor

end
