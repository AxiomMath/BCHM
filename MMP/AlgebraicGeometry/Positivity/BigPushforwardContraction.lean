module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.BigSectionsComparison
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardValuation
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField

/-!
# Push-forwards of big divisors under birational contractions

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties, `φ : X ⤏ Y` a
birational contraction over `U` and `D` an `ℝ`-divisor on `X` big over `U`. Then `φ_* D` is big
over `U`. Every prime divisor `Q` of `Y` is `φ_* P` for a prime divisor `P` of `X` at whose
generic point `φ` is defined, with `ord_Q = ord_P` on `k(X) = k(Y)` and
`coeff_Q (φ_* B) = coeff_P B` for every `ℝ`-divisor `B`. Consequently every section of
`𝒪_X(⌊mD⌋)` over `π⁻¹ V` is a section of `𝒪_Y(⌊m φ_* D⌋)` over `π_Y⁻¹ V`, and
`h⁰_η(𝒪_Y(⌊m φ_* D⌋)) ≥ h⁰_η(𝒪_X(⌊mD⌋))` at the generic point `η` of `U`.

## Main results

* `RationalMap.IsBirationalContractionOver.isBigOver_transformDivisor`: if `D` is big over `U`,
  so is `φ_* D`.

## Implementation notes

The varieties `X` and `Y` are normal varieties over a field `k`; their quasi-projectivity is not
needed. Of the base `U` only separatedness is asked: it is what makes the morphisms `π` and
`π_Y ∘ φ`, which agree on a dense open subset, agree on the whole domain of `φ`. The projectivity
of `π` and `π_Y` is part of `RationalMap.IsBirationalContractionOver`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori Helpers_lem_voc_sections_non_positive

section Aux

/-- The transform of a prime divisor `P` under a partial map `g'` defined at `η_P` is the closure
of `g'(η_P)`. -/
private theorem coe_transform_eq_closure_singleton {X Y : Scheme.{u}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    (Mori.RationalMap.transform φ P.idealSheaf.support : Set Y) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hZ : closure ((P.idealSheaf.support : Set X) ∩ g'.domain) = P.idealSheaf.support := by
    refine le_antisymm ?_ ?_
    · exact closure_minimal Set.inter_subset_left P.idealSheaf.support.isClosed
    · change P.support ⊆ _
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      refine closure_mono (Set.singleton_subset_iff.mpr ⟨?_, hP⟩)
      change P.genericPoint ∈ P.support
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
  rw [← MMP.Positivity.closure_image_eq_transform g' hg' _ hZ,
    TopologicalSpace.Closeds.coe_closure]
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro _ ⟨q, hq, rfl⟩
    have hq' : P.genericPoint ⤳ g'.domain.ι q := by
      have : g'.domain.ι q ∈ P.support := hq
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
      exact specializes_iff_mem_closure.mpr this
    have h1 := (g'.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
      (x := ⟨P.genericPoint, hP⟩)).mp (by rwa [Scheme.Opens.ι_apply])
    exact specializes_iff_mem_closure.mp (h1.map g'.hom.continuous)
  · rw [Set.singleton_subset_iff]
    refine ⟨⟨P.genericPoint, hP⟩, ?_, rfl⟩
    change g'.domain.ι ⟨P.genericPoint, hP⟩ ∈ P.support
    rw [Scheme.Opens.ι_apply, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl

/-- If `φ_* P = E`, every representative of `φ` defined at `η_P` maps `η_P` to `η_E`. -/
private theorem genericPoint_eq_of_transformPrimeDivisor_eq_some {X Y : Scheme.{u}}
    [IsReduced X] [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X}
    {E : Mori.PrimeDivisor Y} (h : Mori.RationalMap.transformPrimeDivisor φ P = some E)
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain) :
    E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩ := by
  have h1 := Mori.RationalMap.support_transformPrimeDivisor h
  rw [coe_transform_eq_closure_singleton g' hg' P hP,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  exact (inseparable_iff_closure_eq.2 h1).eq

/-- Every prime divisor `Q` of `Y` is `φ_* P` for a prime divisor `P` of `X` which has the same
valuation (through the identification `θ` of function fields) and the same image in `U`. -/
private theorem exists_primeDivisor_transfer {X Y U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [Y.IsSeparated] [U.IsSeparated] {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : IsBirationalContractionOver π πY φ) (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) (Q : Mori.PrimeDivisor Y) :
    ∃ P : Mori.PrimeDivisor X, Mori.RationalMap.transformPrimeDivisor φ P = some Q ∧
      P.divisorialValuation.comap θ = Q.divisorialValuation ∧
      π P.genericPoint = πY Q.genericPoint := by
  obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
    by_contra hne
    exact hφ.not_isInverseExceptional Q fun P hP => hne ⟨P, hP⟩
  refine ⟨P, hPQ, MMP.Mori.RationalMap.IsBirational.divisorialValuation_comap_eq hφ.isBirational
    θ hθ hPQ, ?_⟩
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := Scheme.IsSeparated.isSeparated_terminal_from
  obtain ⟨hdef, -⟩ := Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hPQ
  obtain ⟨g, hP, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  have hQ := genericPoint_eq_of_transformPrimeDivisor_eq_some hPQ g hg hP
  have hgS := Flips.RationalMap.IsOver.hom_comp_eq g (hg ▸ hφ.isOver)
  have := congrArg (fun f : g.domain.toScheme ⟶ U => f ⟨P.genericPoint, hP⟩) hgS
  simp only [Scheme.Hom.comp_apply] at this
  rw [hQ]
  exact this.symm

end Aux

/-- **Push-forwards of big divisors under birational contractions are big.** If `φ : X ⤏ Y` is a
birational contraction over `U` of normal varieties and `D` is an `ℝ`-divisor on `X` big over
`U`, then `φ_* D` is big over `U`. -/
@[mmp "lem_bcv_weak_big"]
public theorem IsBirationalContractionOver.isBigOver_transformDivisor {k : Type u} [Field k]
    {X Y U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {D : RDivisor X} (hD : RDivisor.IsBigOver π D) :
    RDivisor.IsBigOver πY (Mori.RationalMap.transformDivisor φ D) := by
  haveI := hX.1
  haveI := hY.1
  haveI : Scheme.IsSeparated Y := Scheme.IsSeparated.of_isSeparated sY
  obtain ⟨θ, hθ⟩ := hφ.isBirational.exists_functionField_ringHom
  refine MMP.Mori.RDivisor.IsBigOver.of_isBirational_of_mem_divisorialSubmodule hX hY
    hφ.isGrothendieckProjective_target hφ.isBirational hφ.isOver θ hθ hD ?_
  intro m _ V g hg
  have hc : ∀ {Z : Scheme.{u}} [IsLocallyNoetherian Z] [IsNormal Z] (E : Mori.PrimeDivisor Z)
      (B : RDivisor Z), (DivisorWithCoeffs.roundDown ((m : ℝ) • B)).coeff E =
        ⌊(m : ℝ) * B.coeff E⌋ := fun E B => by
    rw [DivisorWithCoeffs.coeff_roundDown]
    simp only [DivisorWithCoeffs.coeff, Finsupp.smul_apply, smul_eq_mul]
  rw [mem_divisorialSubmodule_iff'] at hg ⊢
  simp only [hc] at hg ⊢
  intro Q hQ
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  right
  obtain ⟨P, hPQ, hval, hπ⟩ := exists_primeDivisor_transfer hφ θ hθ Q
  have hP : (P.support ∩ (π ⁻¹ᵁ V : X.Opens)).Nonempty := by
    refine (P.genericPoint_mem_iff _).mp ?_
    have hQ' : πY Q.genericPoint ∈ V := (Q.genericPoint_mem_iff (πY ⁻¹ᵁ V)).mpr hQ
    change π P.genericPoint ∈ V
    rw [hπ]
    exact hQ'
  have hθg : θ g ≠ 0 := fun h => hg0 (θ.injective (h.trans (map_zero θ).symm))
  rcases hg P hP with h0 | hle
  · exact absurd h0 hθg
  · have h1 : P.divisorialValuation (θ g) = Q.divisorialValuation g := by
      rw [← hval]
      rfl
    rw [MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hθg,
      MMP.Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg0] at h1
    have h2 := WithZero.exp_injective h1
    rw [IsBirationalContractionOver.coeff_transformDivisor hX.1 hY hφ hPQ D]
    rw [neg_inj.mp h2] at hle
    exact hle

end MMP.BCHM.RationalMap
