module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap

/-!
# Ample models

Let `π : X ⟶ U` be a projective morphism of normal varieties and `D` an `ℝ`-Cartier divisor on
`X`. An *ample model* of `D` over `U` is a rational map `g : X ⤏ Z` over `U` onto a normal variety
`Z` projective over `U` (via `π_Z : Z ⟶ U`), together with an `ℝ`-Cartier divisor `H` on `Z`
ample over `U`, such that whenever `p : W ⟶ X` is a projective birational morphism from a normal
variety `W` for which `q = g ∘ p : W ⟶ Z` is a morphism, `q` is a contraction and, for all
pull-backs `p^* D` and `q^* H`, there is an `ℝ`-divisor `E ≥ 0` on `W` with
`p^* D ∼_{ℝ,U} q^* H + E` and `C ≥ E` for every `C ∈ |p^* D/U|_ℝ`.

## Main definitions

* `IsAmpleModel`: `g : X ⤏ Z`, together with `H`, is an ample model of `D` over `U`.

## Implementation notes

Write `s_X : X ⟶ Spec k` and `s_Z : Z ⟶ Spec k` for the structure morphisms. The variety `W`
carries the structure morphism `p ≫ s_X` to `Spec k`, and the identity `q = g ∘ p` is stated as
`g = q ∘ p⁻¹`: some rational map `h : X ⤏ W` inverse to the birational morphism `p`, followed by
`q`, is `g`. Being a normal variety, `W` is locally noetherian, quasi-compact and normal; the
pull-backs and the real linear system on `W` are stated under these three facts, which are
quantified together with `W`. The base of the linear equivalence and of the real linear system on
`W` is the composite `p ≫ π : W ⟶ U`.

The ampleness of `H` over `U` is `Flips.IsRelativelyAmple π_Z H`, which presents `H` as a positive
combination of `π_Z`-ample Cartier divisors and so contains its being `ℝ`-Cartier. The `ℝ`-Cartier
condition on `D` is `IsAmpleModel.isCartierCombination`. The map `g` is a map over `U`
(`Flips.RationalMap.IsOver π π_Z g`) and a map of varieties over `k`
(`Flips.RationalMap.IsOver s_X s_Z g`). The projectivity of `π` and the quasi-projectivity of `X`
and `U`, standing hypotheses in [BCHM], are not part of this definition.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.6.5][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X Z U : Scheme.{u}}
  [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]

/-- For `π : X ⟶ U` and `π_Z : Z ⟶ U`, the rational map `g : X ⤏ Z` together with the
`ℝ`-divisor `H` on `Z` is an *ample model* of the `ℝ`-Cartier divisor `D` on `X` over `U` if `Z`
is a normal variety, `π_Z` is projective, `g` is a map over `U`, `H` is ample over `U`, and for
every projective birational morphism `p : W ⟶ X` from a normal variety `W` such that
`q = g ∘ p : W ⟶ Z` is a morphism, `q` is a contraction and for all pull-backs `p^* D`, `q^* H`
there is `E ≥ 0` with `p^* D ∼_{ℝ,U} q^* H + E` and `E ≤ C` for every `C ∈ |p^* D/U|_ℝ`. -/
@[mmp "def_voc_ample_model"]
public structure IsAmpleModel (sX : X ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k)) (π : X ⟶ U)
    (πZ : Z ⟶ U) (g : X.RationalMap Z) (D : RDivisor X) (H : RDivisor Z) : Prop where
  /-- `D` is `ℝ`-Cartier. -/
  isCartierCombination : IsCartierCombination D
  /-- `Z` is a normal variety over `k`. -/
  isNormalVariety : IsNormalVariety k sZ
  /-- `π_Z : Z ⟶ U` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective πZ
  /-- `g` is a map over `U`: `π_Z ∘ g = π`. -/
  isOver : Flips.RationalMap.IsOver π πZ g
  /-- `g` is a map of varieties over `k`: `s_Z ∘ g = s_X`. -/
  isOver_spec : Flips.RationalMap.IsOver sX sZ g
  /-- `H` is ample over `U`. -/
  isRelativelyAmple : IsRelativelyAmple πZ H
  /-- For every projective birational `p : W ⟶ X` from a normal variety with `q = g ∘ p` a
  morphism, `q` is a contraction and `p^* D ∼_{ℝ,U} q^* H + E` with `E ≥ 0` below every member of
  `|p^* D/U|_ℝ`. -/
  forall_resolution :
    ∀ (W : Scheme.{u}) (p : W ⟶ X) (q : W ⟶ Z), IsNormalVariety k (p ≫ sX) →
      IsGrothendieckProjective p → IsBirationalMorphism p →
      (∃ h : Scheme.RationalMap X W,
        Mori.RationalMap.IsInverse (X := W) p.toRationalMap h ∧ h.compHom q = g) →
      IsContraction k sZ (p ≫ sX) q ∧
        ∀ [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W] (pD qH : RDivisor W),
          IsRCartierPullback p D pD → IsRCartierPullback q H qH →
          ∃ E : RDivisor W, 0 ≤ E ∧ RDivisor.RLinearlyEquivalentOver (p ≫ π) pD (qH + E) ∧
            ∀ C ∈ RDivisor.realLinearSystemOver (p ≫ π) pD, E ≤ C

end MMP.BCHM.RationalMap
