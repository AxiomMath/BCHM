module

public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints

/-!
# Crepant pull-back of discrepancies over a given structure morphism

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties over a perfect field `k`.
Discrepancies are invariant under crepant pull-back along `f`
(`MMP.Flips.isDiscrepancy_comap_functionFieldMap_iff`), where `Y` is a `k`-scheme through the
composite `f ≫ s_X`. This file restates that invariance for `Y` carrying any structure morphism
`s_Y` over `k` with `f ≫ s_X = s_Y`, as is the case for open subschemes, isomorphisms and models
whose structure morphism is not syntactically the composite.

## Main results

* `MMP.Flips.isDiscrepancy_comap_functionFieldMap_iff_of_comp_eq`: for `f ≫ s_X = s_Y`, `a` is
  the discrepancy `a(ord_E, D)` over `X` if and only if it is the discrepancy `a(ord_E, D_Y)` over
  `Y`, where `div_Y(f^*ω) + D_Y = f^*(div_X(ω) + D)`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **Discrepancies are invariant under crepant pull-back**, for any structure morphism `s_Y` of
the source with `f ≫ s_X = s_Y`: this is `MMP.Flips.isDiscrepancy_comap_functionFieldMap_iff`
with `f ≫ s_X` replaced by `s_Y`. -/
theorem isDiscrepancy_comap_functionFieldMap_iff_of_comp_eq {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety k sX) {n : ℕ} {D : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n)
    (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D))
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsProper f] {sY : Y ⟶ Spec (.of k)} [LocallyOfFiniteType sY]
    (hfs : f ≫ sX = sY) (hY : IsNormalVariety k sY) (hf : IsBirationalMorphism f)
    {D_Y : RDivisor Y}
    (hDY : haveI : IsDominant f := hf.isDominant
      IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + D)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + D_Y))
    (hKY : haveI : IsDominant f := hf.isDominant
      (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor sY n)
    (E : ProperDivisorOver k sY) (a : ℝ) :
    haveI : IsDominant f := hf.isDominant
    IsDiscrepancy sX n (divisorOfForm ω) D (E.valuation.comap (functionFieldMap f)) a ↔
      IsDiscrepancy sY n (divisorOfForm (pullbackRationalPluriForms sX f ω)) D_Y
        E.valuation a := by
  subst hfs
  exact isDiscrepancy_comap_functionFieldMap_iff hX hω hK hKD f hY hf hDY hKY E a

end MMP.Flips
