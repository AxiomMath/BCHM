module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Surface.LogDiscrepancyVector

/-!
# Divisors of the function field of a proper variety have a centre

Let `X` be a proper variety over a field `k` and `v` a divisor of the function field `k(X)`, that
is, the valuation `ord_E` of a prime divisor `E` on some normal variety birational to `X`. The
valuation ring `𝒪_v` contains `k`, so by the valuative criterion of properness it dominates the
local ring `𝒪_{X,x}` of a (unique) point `x ∈ X`; blowing up then realizes `v` as `ord_F` for a
divisor `(Y, f, F)` over `X` with `f` proper. Hence `v` has nonempty centre on `X`.

## Main results

* `Flips.IsDivisorOfFunctionField.hasNonemptyCenter`: on a proper variety, every divisor of the
  function field has nonempty centre.

## Implementation notes

[BCHM] states the result for normal projective varieties over `ℂ`. The argument only uses that
the structure morphism `X → Spec k` is proper, so the statement here is for proper varieties over
an arbitrary field `k`, without normality. A projective variety is proper
(`AlgebraicGeometry.IsProjectiveVariety` gives `AlgebraicGeometry.IsProperVariety` by instance).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.Flips

open MMP.Mori

/-- A divisor of the function field takes values at most `1` on the constants `k ⊆ k(X)`. -/
private theorem IsDivisorOfFunctionField.valuation_algebraMap_le_one {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] {v : Valuation X.functionField ℤᵐ⁰}
    (hv : IsDivisorOfFunctionField k sX v) (c : k) :
    letI := functionFieldAlgebra sX
    v (algebraMap k X.functionField c) ≤ 1 := by
  letI := functionFieldAlgebra sX
  obtain ⟨Y, sY, hY, E, hE⟩ := hv
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  letI := functionFieldAlgebra sY
  obtain ⟨e, rfl⟩ := hE
  letI := stalkAlgebra sY E.genericPoint
  haveI := isScalarTower_stalk_functionField sY E.genericPoint
  rw [Valuation.comap_apply, PrimeDivisor.divisorialValuation_le_one_iff]
  refine ⟨algebraMap k (Y.presheaf.stalk E.genericPoint) c, ?_⟩
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes c).symm

/-- The structure morphism of an integral `k`-scheme restricted to the generic point is `Spec`
of the structure map `k → k(X)`. -/
private theorem fromSpecStalk_genericPoint_comp {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] :
    letI := functionFieldAlgebra sX
    X.fromSpecStalk (genericPoint X) ≫ sX =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
  have h1 := Scheme.toSpecΓ_naturality sX
  rw [← SpecMap_ΓSpecIso_hom] at h1
  have h2 : sX = X.toSpecΓ ≫ Spec.map sX.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
    rw [← Category.assoc, ← h1, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  conv_lhs => rw [h2]
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- On a proper variety, the valuation ring of a divisor of the function field dominates the
local ring of a point: the valuative criterion lifts `Spec 𝒪_v ⟶ Spec k` to `X`. -/
private theorem IsDivisorOfFunctionField.exists_dominated_point {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsProper sX]
    {v : Valuation X.functionField ℤᵐ⁰} (hv : IsDivisorOfFunctionField k sX v) :
    ∃ x : X, (∀ a : X.presheaf.stalk x, v (algebraMap _ X.functionField a) ≤ 1) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x),
        v (algebraMap _ X.functionField a) < 1 := by
  letI := functionFieldAlgebra sX
  let R := v.valuationSubring
  let φ : k →+* R :=
    (algebraMap k X.functionField).codRestrict R fun c =>
      (v.mem_valuationSubring_iff _).2 (IsDivisorOfFunctionField.valuation_algebraMap_le_one sX hv c)
  have hex : ValuativeCriterion.Existence sX := by
    have h : @IsProper _ _ sX := ‹_›
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1.existence
  let S : ValuativeCommSq sX :=
    { R := R
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := Spec.map (CommRingCat.ofHom φ)
      commSq := ⟨by
        rw [fromSpecStalk_genericPoint_comp, ← Spec.map_comp]
        rfl⟩ }
  obtain ⟨⟨l, hl₁, -⟩⟩ := (hex S).exists_lift
  have hl₁' : Spec.map (CommRingCat.ofHom (algebraMap R X.functionField)) ≫ l =
      X.fromSpecStalk (genericPoint X) := hl₁
  set x := l (IsLocalRing.closedPoint R)
  have hx : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  let f := Scheme.stalkClosedPointTo l
  have hf : f ≫ CommRingCat.ofHom (algebraMap R X.functionField) =
      X.presheaf.stalkSpecializes hx := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl₁',
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hfa : ∀ a : X.presheaf.stalk x,
      algebraMap _ X.functionField a = ((f.hom a : R) : X.functionField) := fun a =>
    (congrArg (fun q => q.hom a) hf).symm
  refine ⟨x, fun a => ?_, fun a ha => ?_⟩
  · rw [hfa]
    exact (f.hom a).2
  · rw [hfa]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
      (fun hu => (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_of_map_unit f.hom a hu))

/-- **Every divisor has a centre on a proper variety.** Let `X` be a proper variety over a field
`k` and `v` a divisor of `k(X)`. Then `v` has nonempty centre on `X`: it is `ord_F` for some
divisor `(Y, f, F)` over `X` with `f` proper. -/
@[mmp "lem_bcv_scaling_centre_projective"]
public theorem IsDivisorOfFunctionField.hasNonemptyCenter {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] (hX : Mori.IsProperVariety k sX)
    {v : Valuation X.functionField ℤᵐ⁰} (hv : IsDivisorOfFunctionField k sX v) :
    HasNonemptyCenter k sX v := by
  haveI : AlgebraicGeometry.IsVariety k sX := hX.toIsVariety
  haveI : IsProper sX := hX.toIsProper
  obtain ⟨x, h1, h2⟩ := hv.exists_dominated_point
  obtain ⟨D, -, hD, -⟩ := exists_properDivisorOver_isProjective_of_dominates sX hv x h1 h2
  exact ⟨hv, D, hD⟩

end MMP.Flips
