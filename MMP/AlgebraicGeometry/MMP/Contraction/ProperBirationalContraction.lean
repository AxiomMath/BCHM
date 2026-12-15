module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform

/-!
# Proper birational morphisms are birational contractions

Let `π : X ⟶ U` and `π_Z : Z ⟶ U` be projective morphisms, with `X` a variety and `Z` a normal
variety over a field `k`, and let `f : X ⟶ Z` be a proper birational morphism with
`π_Z ∘ f = π`. Then `f`, viewed as a rational map, is a birational contraction over `U`: it is a
modification and a map over `U`; being a morphism, it is defined everywhere, hence a morphism in
codimension one; and every prime divisor of `Z` is the push-forward `f_* P` of a prime divisor `P`
of `X` (its strict transform), so no prime divisor of `Z` is `f⁻¹`-exceptional.

## Main results

* `BCHM.RationalMap.isBirationalContractionOver_toRationalMap`: a proper birational morphism over
  `U` between varieties projective over `U`, with normal target, is a birational contraction over
  `U`.

## Implementation notes

In [BCHM], §3.1, `X` and `Z` are normal varieties over `ℂ`. Only the normality of `Z` is used
(through the existence of strict transforms of prime divisors of `Z`, see
`BCHM.existsUnique_transformPrimeDivisor_eq_some`), and any base field will do. Nothing is assumed
of `U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

/-- **A proper birational morphism is a birational contraction.** Let `π : X ⟶ U` and
`π_Z : Z ⟶ U` be projective morphisms, with `X` a variety and `Z` a normal variety over `k`, and
let `f : X ⟶ Z` be a proper birational morphism with `π_Z ∘ f = π`. Then `f` is a birational
contraction over `U`. -/
@[mmp "lem_bcv_scaling_morphism_birational_contraction"]
public theorem isBirationalContractionOver_toRationalMap
    {k : Type u} [Field k] {X Z U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)} (hX : Mori.IsVariety k sX) (hZ : Mori.IsNormalVariety k sZ)
    {f : X ⟶ Z} (hfs : f ≫ sZ = sX) [IsProper f] (hf : Mori.IsBirationalMorphism f)
    {π : X ⟶ U} {πZ : Z ⟶ U} (hπ : IsGrothendieckProjective π)
    (hπZ : IsGrothendieckProjective πZ) (hfπ : f ≫ πZ = π) :
    IsBirationalContractionOver π πZ f.toRationalMap := by
  refine ⟨hπ, hπZ, hf, ?_, ?_, ?_⟩
  · change f.toRationalMap.compHom πZ = π.toRationalMap
    rw [← hfπ]
    rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
    rfl
  · change 2 ≤ Mori.closedsCodimension (Mori.RationalMap.dom f.toRationalMap).compl
    rw [Mori.RationalMap.dom_toRationalMap_hom]
    refine Mori.le_closedsCodimension_iff.mpr fun W hW => ?_
    exfalso
    obtain ⟨x, hx⟩ := W.2.nonempty
    exact hW hx trivial
  · intro F
    obtain ⟨G, hG, -⟩ := MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hZ
      (hfs ▸ hX) hf F
    intro h
    exact h G hG

end MMP.BCHM.RationalMap
