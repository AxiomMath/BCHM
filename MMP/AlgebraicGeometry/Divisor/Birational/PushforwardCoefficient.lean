module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Morphisms.Separated

/-!
# Coefficients of push-forwards under birational contractions

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties, `φ : X ⤏ Y` a
birational contraction over `U`, `P` a prime divisor of `X` whose push-forward `φ_* P = Q` is a
prime divisor of `Y`, and `B` an `ℝ`-divisor on `X`. Then the coefficient of `Q` in `φ_* B` is the
coefficient of `P` in `B`. The push-forward `φ_* B` collects the coefficients of all prime divisors
`P'` of `X` with `φ_* P' = Q`; since `φ` is birational and `Y` is normal, the local ring of `X` at
the generic point of such a `P'` is the discrete valuation ring `𝒪_{Y,Q}`, and as `X` is separated
the generic point of `P'` is determined by it, so `P' = P`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.coeff_transformDivisor`:
  `coeff_Q (φ_* B) = coeff_P B` when `φ_* P = Q`.

## Implementation notes

The hypothesis `φ_* P = Q ≠ 0` is stated at the level of prime divisors as
`Mori.RationalMap.transformPrimeDivisor φ P = some Q`; the push-forward of divisors
`Mori.RationalMap.transformDivisor φ` is its linear extension.

The varieties `X`, `Y` and `U` of [BCHM] are normal. Here only `Y` is assumed normal, so that
`𝒪_{Y,Q}` is a discrete valuation ring; `X` is assumed to be a variety and `U` is an arbitrary
scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon and J. McKernan, *Existence of minimal models for varieties
  of log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori

section Helpers

variable {X Y : Scheme.{u}}

/-- The transform of a prime divisor `P` under a partial map `g'` defined at `η_P` is the closure
of `g'(η_P)`. -/
private theorem coe_transform_eq_closure_singleton [IsReduced X]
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
  rw [← MMP.Positivity.closure_image_eq_transform g' hg' _ hZ, TopologicalSpace.Closeds.coe_closure]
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
private theorem genericPoint_eq_of_transformPrimeDivisor_eq_some [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y} {P : Mori.PrimeDivisor X}
    {E : Mori.PrimeDivisor Y} (h : Mori.RationalMap.transformPrimeDivisor φ P = some E)
    (g' : X.PartialMap Y) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain) :
    E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩ := by
  have h1 := Mori.RationalMap.support_transformPrimeDivisor h
  rw [coe_transform_eq_closure_singleton g' hg' P hP,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  exact (inseparable_iff_closure_eq.2 h1).eq

/-- A birational map `φ : X ⤏ Y` between integral separated schemes with `Y` normal is injective
on the prime divisors it retains: two prime divisors of `X` with the same transform `E` are
equal. -/
private theorem eq_of_transformPrimeDivisor_eq_some [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [Scheme.IsSeparated X] [Scheme.IsSeparated Y]
    {φ : X.RationalMap Y} {ψ : Y.RationalMap X} (hψ : Mori.RationalMap.IsInverse φ ψ)
    {D₁ D₂ : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (h₁ : Mori.RationalMap.transformPrimeDivisor φ D₁ = some E)
    (h₂ : Mori.RationalMap.transformPrimeDivisor φ D₂ = some E) : D₁ = D₂ := by
  obtain ⟨e, he, -⟩ := hψ
  set g := φ.toPartialMap with hg
  have hgφ : g.toRationalMap = φ := Scheme.RationalMap.toRationalMap_toPartialMap φ
  have hd₁ : D₁.genericPoint ∈ g.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₁).1
  have hd₂ : D₂.genericPoint ∈ g.domain :=
    (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h₂).1
  have hx₁ := genericPoint_eq_of_transformPrimeDivisor_eq_some h₁ g hgφ hd₁
  have hx₂ := genericPoint_eq_of_transformPrimeDivisor_eq_some h₂ g hgφ hd₂
  haveI : Nonempty g.domain := ⟨⟨_, hd₁⟩⟩
  obtain ⟨W, hW, hWe, hWg, hres⟩ :=
    Scheme.PartialMap.toRationalMap_eq_iff.mp (he.trans hgφ.symm)
  simp only [Scheme.PartialMap.restrict_hom] at hres
  have hWne : (W : Set X).Nonempty := hW.nonempty
  haveI : Nonempty W := hWne.to_subtype
  let W' : g.domain.toScheme.Opens := (X.homOfLE hWg).opensRange
  have hW'ι : W'.ι = (X.homOfLE hWg).isoOpensRange.inv ≫ X.homOfLE hWg := by
    rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
  have hcomp : W'.ι ≫ g.hom =
      (X.homOfLE hWg).isoOpensRange.inv ≫ X.homOfLE hWe ≫ e.toPartialMap.hom := by
    rw [hW'ι, Category.assoc, ← hres]
  haveI he' : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  haveI : IsOpenImmersion (W'.ι ≫ g.hom) := by
    rw [hcomp]
    infer_instance
  haveI : Nonempty W' := ⟨(X.homOfLE hWg).isoOpensRange.hom (Classical.arbitrary W)⟩
  haveI : IsDominant (W'.ι ≫ g.hom) :=
    ⟨(W'.ι ≫ g.hom).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  haveI : IsDominant g.hom := IsDominant.of_comp W'.ι g.hom
  haveI : IsSeparated g.hom := by
    have : g.hom ≫ Limits.terminal.from Y = g.domain.ι ≫ Limits.terminal.from X :=
      Limits.terminal.hom_ext _ _
    haveI : IsSeparated (g.hom ≫ Limits.terminal.from Y) := by rw [this]; infer_instance
    exact IsSeparated.of_comp g.hom (Limits.terminal.from Y)
  have hμ : Function.Bijective (AlgebraicGeometry.functionFieldMap g.hom) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion g.hom W'
      ⟨_, (Classical.arbitrary W').2⟩
  have := E.isDiscreteValuationRing_localRing
  haveI : ValuationRing (Y.presheaf.stalk (g.hom ⟨_, hd₁⟩)) := by
    rw [← hx₁]; infer_instance
  haveI : ValuationRing (Y.presheaf.stalk (g.hom ⟨_, hd₂⟩)) := by
    rw [← hx₂]; infer_instance
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing g.hom hμ ⟨_, hd₁⟩
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing g.hom hμ ⟨_, hd₂⟩
  have h := MMP.Positivity.eq_of_isIso_stalkMap g.hom hμ (x₁ := ⟨_, hd₁⟩) (x₂ := ⟨_, hd₂⟩)
    (hx₂.symm.trans hx₁)
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (congrArg Subtype.val h)

end Helpers

/-- **Push-forward coefficients along a birational contraction.** Let `φ : X ⤏ Y` be a
birational contraction over `U` between varieties over `k` with `Y` normal, `P` a prime divisor of
`X` with `φ_* P = Q` a prime divisor of `Y`, and `B` an `ℝ`-divisor on `X`. Then the coefficient
of `Q` in `φ_* B` is the coefficient of `P` in `B`. -/
@[mmp "lem_bcv_model_pushforward_coefficient"]
public theorem IsBirationalContractionOver.coeff_transformDivisor
    {k : Type u} [Field k] {X Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : Mori.IsVariety k sX) (hY : IsNormalVariety k sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hPQ : Mori.RationalMap.transformPrimeDivisor φ P = some Q) (B : RDivisor X) :
    (Mori.RationalMap.transformDivisor φ B).coeff Q = B.coeff P := by
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal Y := hY.2
  haveI : IsLocallyNoetherian Y := by
    haveI := hY.1
    exact LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : IsSeparated sX := hX.toIsSeparated
  haveI : IsSeparated sY := hY.1.toIsSeparated
  haveI : X.IsSeparated := .of_hom sX
  haveI : Y.IsSeparated := .of_hom sY
  obtain ⟨ψ, hψ⟩ := hφ.isBirational.exists_isInverse
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hPQ
    (fun P' hP' => eq_of_transformPrimeDivisor_eq_some hψ hP' hPQ) B

end MMP.BCHM.RationalMap
