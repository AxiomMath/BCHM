module
public import MMP.AlgebraicGeometry.Geometrically.GenericFibreIntegral

/-!
# The base-changed component of a contraction is a variety

Let `k` be a field of characteristic zero, `f : X ⟶ Y` a contraction of `k`-varieties with `X`
normal, and `α : Y' ⟶ Y` a dominant morphism from a `k`-variety `Y'`. Let `Z` be the closure, with
its reduced structure, of the image of `X ×_Y Spec k(Y') → X ×_Y Y'`. Then `Z` is integral, and
with the structure morphism `Z → X ×_Y Y' → Y' → Spec k` it is a `k`-variety.

Since `α` is dominant, `Spec k(Y') → Y` factors through the generic point of `Y`, so
`X ×_Y Spec k(Y')` is the base change of the generic fibre of `f` to `k(Y')`, which is integral
because the generic fibre of a contraction is geometrically integral. The closure of the image of
an integral scheme, with its reduced structure, is integral, and `Z` is a closed subscheme of
`X ×_Y Y'`, which is proper over the variety `Y'`.

## Main results

* `Flips.IsContraction.isVariety_subscheme_vanishingIdeal_closure_range`: `Z` is a `k`-variety;
  in particular it is integral, which is the integrality hypothesis in `Flips.IsInducedFibration`.

## Implementation notes

The scheme `Z` is written exactly as in `Flips.IsInducedFibration`: the closed subscheme of
`X ×_Y Y'` cut out by the vanishing ideal of the closure of the image of
`pullback.map _ _ _ _ (𝟙 X) (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) _ _`, which is the reduced
induced structure. In [Ambro2004] the statement is over `ℂ`, with all varieties normal and `α`
generically finite and a morphism of varieties; only characteristic zero, the normality of `X`,
the dominance of `α` and that `Y'` is a `k`-variety are used. The structure morphism of `Z` is
taken through `Y'`, so `α` need not commute with the structure morphisms.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace MMP.Flips.IsContraction

private lemma isIntegral_subscheme_vanishingIdeal_closure_range {X W : Scheme.{u}} [IsIntegral W]
    (g : W ⟶ X) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure (Set.range g), isClosed_closure⟩ : Closeds X)).subscheme := by
  set I := Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (Set.range g), isClosed_closure⟩ : Closeds X)
  have hirr : IsIrreducible (closure (Set.range g)) := by
    have := (IrreducibleSpace.isIrreducible_univ W).image g g.continuous.continuousOn
    rw [Set.image_univ] at this
    exact this.closure
  have hrange : Set.range I.subschemeι = closure (Set.range g) := by
    rw [Scheme.IdealSheafData.range_subschemeι]; rfl
  have h1 : IrreducibleSpace (Set.range I.subschemeι) :=
    isIrreducible_iff_irreducibleSpace.mp (hrange ▸ hirr)
  have e := I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  have : IrreducibleSpace I.subscheme := (Homeomorph.irreducibleSpace_iff e).mpr h1
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma isIntegral_pullback_of_geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (hG : GeometricallyIntegral (f.fiberToSpecResidueField y)) {K : Type u} [Field K]
    (ρ : Spec (.of K) ⟶ Spec (Y.residueField y)) :
    IsIntegral (pullback f (ρ ≫ Y.fromSpecResidueField y)) := by
  have w : pullback.fst f (ρ ≫ Y.fromSpecResidueField y) ≫ f =
      (pullback.snd f (ρ ≫ Y.fromSpecResidueField y) ≫ ρ) ≫ Y.fromSpecResidueField y := by
    simp [pullback.condition]
  let l : pullback f (ρ ≫ Y.fromSpecResidueField y) ⟶ pullback f (Y.fromSpecResidueField y) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ ρ) w
  have h : IsPullback l (pullback.snd f (ρ ≫ Y.fromSpecResidueField y))
      (f.fiberToSpecResidueField y) ρ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f (Y.fromSpecResidueField y)) (v₁₃ := f)
      (h₂₂ := Y.fromSpecResidueField y) ?_
      (by simp [l, Scheme.Hom.fiberToSpecResidueField]) (IsPullback.of_hasPullback _ _)
    simpa [l] using IsPullback.of_hasPullback f (ρ ≫ Y.fromSpecResidueField y)
  exact hG.geometrically_isIntegral ρ l (pullback.snd _ _) h

private lemma exists_factor_residueField {Y : Scheme.{u}} {K : Type u} [Field K]
    (h : Spec (.of K) ⟶ Y) (y : Y) (hy : h (IsLocalRing.closedPoint K) = y) :
    ∃ ρ : Spec (.of K) ⟶ Spec (Y.residueField y), h = ρ ≫ Y.fromSpecResidueField y := by
  subst hy
  exact ⟨_, (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y h).symm⟩

/-- Let `f : X ⟶ Y` be a contraction of varieties over a field `k` of characteristic zero with `X`
normal, and `α : Y' ⟶ Y` a dominant morphism from a `k`-variety `Y'`. Then the closure `Z`, with
its reduced structure, of the image of `X ×_Y Spec k(Y') → X ×_Y Y'` is integral and, with the
structure morphism `Z → X ×_Y Y' → Y' → Spec k`, a `k`-variety. -/
@[mmp "lem_cbf_induced_fibration_exists"]
public theorem isVariety_subscheme_vanishingIdeal_closure_range {k : Type u} [Field k]
    [CharZero k] {X Y Y' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    {f : X ⟶ Y} (hf : IsContraction k sY sX f) [IsNormal X] [IsIntegral Y']
    {sY' : Y' ⟶ Spec (.of k)} (hY' : Mori.IsVariety k sY') (α : Y' ⟶ Y) [IsDominant α] :
    let g : pullback f (Y'.fromSpecStalk (genericPoint Y') ≫ α) ⟶ pullback f α :=
      pullback.map _ _ _ _ (𝟙 X) (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp)
    let Z := Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range g), isClosed_closure⟩
    Mori.IsVariety k (Z.subschemeι ≫ pullback.snd f α ≫ sY') := by
  intro g Z
  haveI : IsIntegral Y := hf.isVariety_target.toIsIntegral
  haveI := hf.isProper
  haveI := hY'.toIsSeparated
  haveI := hY'.toLocallyOfFiniteType
  haveI := hY'.toQuasiCompact
  have hG := geometricallyIntegral_fiberToSpecResidueField_genericPoint hf
  letI : Field (Y'.presheaf.stalk (genericPoint Y')) := inferInstanceAs (Field Y'.functionField)
  have hpt : (Y'.fromSpecStalk (genericPoint Y') ≫ α) (IsLocalRing.closedPoint
      (Y'.presheaf.stalk (genericPoint Y'))) = genericPoint Y := by
    show α (Y'.fromSpecStalk (genericPoint Y') (IsLocalRing.closedPoint _)) = _
    rw [Scheme.fromSpecStalk_closedPoint]
    exact apply_genericPoint_eq_genericPoint α
  obtain ⟨ρ, hρ⟩ := exists_factor_residueField
    (K := Y'.presheaf.stalk (genericPoint Y')) (Y'.fromSpecStalk (genericPoint Y') ≫ α) _ hpt
  haveI : IsIntegral (pullback f (Y'.fromSpecStalk (genericPoint Y') ≫ α)) := by
    rw [hρ]
    exact isIntegral_pullback_of_geometricallyIntegral f _ hG ρ
  haveI : IsIntegral Z.subscheme := isIntegral_subscheme_vanishingIdeal_closure_range g
  exact {}

end MMP.Flips.IsContraction

end
