module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.MMP.Termination.LiftDivisor
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSettingBounds
public import MMP.AlgebraicGeometry.Singularities.KltSmallerBoundary
public import MMP.AlgebraicGeometry.Singularities.Adjunction.PltAdjunctionKlt
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentSmooth
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentChoiceFree
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidueExists
public import MMP.AlgebraicGeometry.Singularities.LogSmoothPlt

/-!
# The lifted boundary on the restricted divisor is klt

Let `(π, π_Y, Δ, φ)` be a restriction setting over `U`, with `S = ⌊Δ⌋`, `T = φ_* S`,
`Γ = φ_* Δ` and `Θ = (Δ - S)|_S`, such that `(S, Θ)` is terminal, `T` is normal and the induced
map `τ = φ_S : S ⤏ T` is a birational contraction over `U`. Let `Ψ = Diff_T(Γ - T)`. Then the
pair `(S, Ξ(τ, Θ, Ψ))` is a Kawamata log terminal log pair.

The divisor `S` is a component of the snc divisor `Supp Δ`, hence smooth, and the coefficients
of `Θ` lie in `[0, 1)`; together with terminality this makes `(S, Θ)` klt. Since
`0 ≤ Ξ(τ, Θ, Ψ) ≤ Θ`, lowering the boundary keeps the pair klt.

## Main results

* `BCHM.IsRestrictionSetting.isKawamataLogTerminal_liftDivisor`: `(S, Ξ(τ, Θ, Ψ))` is a log pair
  which is klt for every canonical divisor of `S`.

## Implementation notes

The varieties are schemes over `ℂ` in `Scheme.{0}`. The prime divisors `S` and `T` are schemes
through their reduced closed subscheme structures, with structure morphisms `S ⟶ X ⟶ Spec ℂ` and
`T ⟶ Y ⟶ Spec ℂ`, and lie over `U` through `π` and `π_Y`. The relation `T = φ_* S` is
`Mori.RationalMap.transformPrimeDivisor φ S = some T`. The dimension of `X` is written `n + 1`,
so that `S` and `T` have dimension `n` and the different is computed with forms of degrees `n + 1`
and `n`.

The normality of `S` and of `T` are instance arguments; the former also follows from the log
smoothness of `(X, Δ)`. The conclusion asserts that `(S, Ξ)` is a log pair, and that it is klt
with respect to every canonical divisor of `S`; klt does not depend on the canonical divisor.

[BCHM] also fixes an effective `ℝ`-divisor `A` on `X`, nef over `U`, with `Δ - S - A ≥ 0`. It
enters only through the bounds `A|_S ≤ Ξ ≤ Θ`, and `A = 0` satisfies all its conditions, so it is
omitted.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsRestrictionSetting

open MMP.Mori MMP.Flips

/-- On a smooth scheme every `ℝ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_forall_isCartier_aux {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] (hcart : ∀ D : Divisor X, D.IsCartier)
    (D : RDivisor X) : IsCartierCombination D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | add D D' h h' => exact IsCartierCombination.add h h'
  | single P r =>
    refine ⟨1, fun _ => r, fun _ => Finsupp.single P 1,
      fun _ => hcart _, ?_⟩
    ext Q
    simp only [← MMP.Flips.toRDivisor_eq_mapCoeffs, Fin.sum_univ_one,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    by_cases hQ : P = Q
    · subst hQ
      simp [DivisorWithCoeffs.coeff]
    · simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, hQ]

/-- **The lifted boundary on the restricted divisor is klt.** Let `(π, π_Y, Δ, φ)` be a
restriction setting over `U` with `S = ⌊Δ⌋`, `T = φ_* S`, `Θ = (Δ - S)|_S`, such that `(S, Θ)` is
terminal, `T` is normal and `τ = φ_S : S ⤏ T` is a birational contraction over `U`, and let
`Ψ = Diff_T(φ_* Δ - T)`. Then `(S, Ξ(τ, Θ, Ψ))` is a log pair, klt for every canonical divisor
of `S`. -/
@[mmp "lem_bsl_terminal_negative_klt"]
public theorem isKawamataLogTerminal_liftDivisor
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : IsRestrictionSetting sX sY sU π πY (n + 1) K Δ φ)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    [IsIntegral S.idealSheaf.subscheme] [IsLocallyNoetherian S.idealSheaf.subscheme]
    [IsNormal S.idealSheaf.subscheme] [CompactSpace S.idealSheaf.subscheme]
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [IsNormal T.idealSheaf.subscheme] [CompactSpace T.idealSheaf.subscheme]
    {Θ : RDivisor S.idealSheaf.subscheme}
    (hΘ : RDivisor.IsRestriction S.idealSheaf.subschemeι S (Δ - Finsupp.single S 1) Θ)
    (hterm : IsTerminalPair (S.idealSheaf.subschemeι ≫ sX) Θ)
    (hτ : RationalMap.IsBirationalContractionOver (S.idealSheaf.subschemeι ≫ π)
      (T.idealSheaf.subschemeι ≫ πY) (RationalMap.inducedMap φ hST))
    {Ψ : RDivisor T.idealSheaf.subscheme}
    (hΨ : RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n
      (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1) Ψ) :
    IsLogPair (S.idealSheaf.subschemeι ≫ sX)
        (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ) ∧
      ∀ K_S : Divisor S.idealSheaf.subscheme,
        K_S.IsCanonicalDivisor (S.idealSheaf.subschemeι ≫ sX) n →
        IsKawamataLogTerminal (S.idealSheaf.subschemeι ≫ sX) n K_S
          (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ) := by
  classical
  haveI : PerfectField ℂ := inferInstance
  have hφ := h.isWeakLogCanonicalModel
  obtain ⟨⟨hXn, hbd⟩, hK, hKΔ, -⟩ := id hφ.isLogCanonical
  have hdimX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := hK.topologicalKrullDim_eq
  have hdimX' : topologicalKrullDim X = (n : WithBot ℕ∞) + 1 := by rw [hdimX]; norm_cast
  have hplt : IsPurelyLogTerminal sX Δ :=
    IsLogSmooth.isPurelyLogTerminal h.isLogSmooth hbd (Or.inr ⟨S, hS⟩)
  have hΔS : Δ.coeff S = 1 := by
    have h1 : ⌊Δ.coeff S⌋ = 1 := by
      have h0 := congrArg (fun D : Divisor X => D.coeff S) hS
      simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_single_self] at h0
      exact h0
    have h2 := Int.floor_eq_iff.mp h1
    have h3 : ∀ P, 0 ≤ Δ.coeff P ∧ Δ.coeff P ≤ 1 := hbd
    push_cast at h2
    linarith [h2.1, (h3 S).2]
  have hBS : (Δ - Finsupp.single S 1 : RDivisor X).coeff S = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hΔS, DivisorWithCoeffs.coeff_single_self]
    norm_num
  have hB0 : 0 ≤ Δ - Finsupp.single S 1 := by
    intro E
    change (0 : ℝ) ≤ (Δ - Finsupp.single S 1 : RDivisor X).coeff E
    by_cases hE : E = S
    · subst hE; rw [hBS]
    · rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_single_of_ne (Ne.symm hE)]
      have h3 : ∀ P, 0 ≤ Δ.coeff P ∧ Δ.coeff P ≤ 1 := hbd
      simpa using (h3 E).1
  have hsmX : IsSmoothScheme sX := h.isLogSmooth.isSmoothScheme
  haveI : Smooth sX := (isSmoothScheme_iff sX).mp hsmX
  have hsncM : DivisorWithCoeffs.IsSNC sX (∑ E ∈ Δ.support, Finsupp.single E (1 : ℤ)) :=
    MMP.Flips.IsSNCDivisor.isSNC hXn.1 hsmX h.isLogSmooth.isSNCDivisor
  have hSsm : Smooth (S.idealSheaf.subschemeι ≫ sX) := by
    have hSΔ : S ∈ Δ.support := Finsupp.mem_support_iff.mpr (by
      change Δ.coeff S ≠ 0
      rw [hΔS]; exact one_ne_zero)
    have hmem : S ∈ (∑ E ∈ Δ.support, Finsupp.single E (1 : ℤ) : Divisor X).support := by
      rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply]
      simp [Finsupp.single_apply, hSΔ]
    have h' := MMP.Fourfold.smooth_iSup_idealSheaf_of_isSNC sX hsncM {S}
      (Finset.singleton_subset_iff.2 hmem)
    rwa [show (⨆ F ∈ ({S} : Finset (Mori.PrimeDivisor X)), F.idealSheaf) = S.idealSheaf by
      simp] at h'
  have hsmS : IsSmoothScheme (S.idealSheaf.subschemeι ≫ sX) := (isSmoothScheme_iff _).mpr hSsm
  have hP : Set.range S.idealSheaf.subschemeι.base = (S.support : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjη : S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme) = S.genericPoint :=
    rfl
  obtain ⟨σ, ρ, hσ, hρ, hres⟩ := exists_isTopFormResidue sX S.idealSheaf.subschemeι S hjη hdimX'
  have hdiff : RDivisor.IsDifferent sX S.idealSheaf.subschemeι S σ ρ
      (Δ - Finsupp.single S 1) Θ :=
    (RDivisor.isDifferent_iff_isRestriction sX hdimX' S.idealSheaf.subschemeι S hP hres _ Θ).2 hΘ
  have hcart : IsCartierCombination
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single S 1 + (Δ - Finsupp.single S 1)) :=
    isCartierCombination_of_forall_isCartier_aux (MMP.Fourfold.isCartier_of_isSmoothScheme hsmX) _
  have hFI : RDivisor.IsFormIndependentDifferent sX S.idealSheaf.subschemeι S n
      (Δ - Finsupp.single S 1) Θ :=
    (RDivisor.isDifferent_iff_isFormIndependentDifferent hXn hP hdimX hσ hρ hres hBS hcart Θ).1
      hdiff
  have hkltΘ : ∀ K_S : Divisor S.idealSheaf.subscheme,
      K_S.IsCanonicalDivisor (S.idealSheaf.subschemeι ≫ sX) n →
      IsKawamataLogTerminal (S.idealSheaf.subschemeι ≫ sX) n K_S Θ := fun K_S hKS =>
    BCHM.IsPurelyLogTerminal.isKawamataLogTerminal_of_isFormIndependentDifferent hP hdimX hplt hS
      hFI hKS
  have hnef : Flips.IsRelativelyNef ℂ sX π (0 : RDivisor X) := by
    refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun C _ x hx => ?_⟩
    obtain ⟨-, d, -, -, hxd⟩ := hx
    simp [hxd]
  have h0res : RDivisor.IsRestriction S.idealSheaf.subschemeι S (0 : RDivisor X)
      (0 : RDivisor S.idealSheaf.subscheme) :=
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp,
      fun i => i.elim0, by simp⟩
  obtain ⟨hΞ0, hΞΘ⟩ := le_liftDivisor_and_liftDivisor_le h hS hST hτ hΘ hΨ (A := 0) le_rfl hnef
    (by simpa using hB0) h0res
  obtain ⟨hSv, -, n', K', hK', -⟩ := hterm.toIsLogPair
  have hcartΞ : ∀ K_S : Divisor S.idealSheaf.subscheme,
      IsCartierCombination (Divisor.toRDivisor K_S +
        RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ) := fun K_S =>
    isCartierCombination_of_forall_isCartier_aux (MMP.Fourfold.isCartier_of_isSmoothScheme hsmS) _
  refine ⟨⟨hSv, DivisorWithCoeffs.isEffective_iff_nonneg.mpr hΞ0, n', K', hK', hcartΞ K'⟩,
    fun K_S hKS => ?_⟩
  exact IsKawamataLogTerminal.of_le (hkltΘ K_S hKS) hΞ0 hΞΘ (hcartΞ K_S)

end MMP.BCHM.IsRestrictionSetting
