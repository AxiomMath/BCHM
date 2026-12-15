module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic

/-!
# Triples on a normal variety

Let `X` be a normal variety over a field `k`. A *triple* `(f, Σ, G)` on `X` consists of a
reduced divisor `G` on `X`, a log resolution `f : Y ⟶ X` of `(X, G)` and a reduced snc divisor
`Σ` on `Y` containing every `f`-exceptional prime divisor and the strict transform `f⁻¹_* G`.

## Main definitions

* `BCHM.LogResolutionTriple`: a triple `(f, Σ, G)` on `X`.

## Implementation notes

The source `Y` of the log resolution is a field of the structure rather than a parameter, so
triples on the same `X` with different sources have the same type.

Normality of `X` is not a separate field: a log resolution of `(X, G)` (`Flips.IsLogResolution`) is
in particular one of the log variety `(X, G)`, and `X` is a normal variety. Being reduced is part
of `Flips.IsSNCDivisor`, so `Σ` carries no separate reducedness field. A reduced divisor `G` is a
`ℤ`-divisor whose coefficients are `0` or `1` (`Intersection.IsReducedEffective`); it is regarded
as an `ℝ`-divisor for the log resolution.

Since `Σ` is reduced, "`Σ` contains the prime divisor `P`" is `Σ.coeff P = 1`. The strict transform
`f⁻¹_* G` is `Flips.birationalInverseTransform f hf G`, which needs a proof `hf` that `f` is
birational; such a proof is part of the log resolution, and since proofs of a proposition are equal
the containment is stated for every such proof.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1, after Definition 1.1.4
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A *triple* `(f, Σ, G)` on a normal variety `X` over `k`: a reduced divisor `G` on `X`, a log
resolution `f : Y ⟶ X` of `(X, G)` and a reduced snc divisor `Σ` on `Y` containing every
`f`-exceptional prime divisor and the strict transform `f⁻¹_* G`. -/
@[mmp "def_bcv_general_ample"]
public structure LogResolutionTriple {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) where
  /-- The source `Y` of the log resolution. -/
  Y : Scheme.{u}
  /-- The log resolution `f : Y ⟶ X`. -/
  f : Y ⟶ X
  /-- The reduced snc divisor `Σ` on `Y`. -/
  sigma : Divisor Y
  /-- The reduced divisor `G` on `X`. -/
  G : Divisor X
  /-- `G` is reduced: its coefficients are `0` or `1`. -/
  isReducedEffective_G : MMP.Intersection.IsReducedEffective G
  /-- `f` is a log resolution of `(X, G)`. -/
  isLogResolution : IsLogResolution sX (Divisor.toRDivisor G) f
  /-- `Σ` is a reduced snc divisor on `Y`. -/
  isSNCDivisor_sigma : IsSNCDivisor (f ≫ sX) sigma
  /-- `Σ` contains every `f`-exceptional prime divisor. -/
  coeff_sigma_eq_one_of_isExceptional :
    ∀ P : Mori.PrimeDivisor Y, IsExceptionalPrimeDivisor sX f P → sigma.coeff P = 1
  /-- `Σ` contains the strict transform `f⁻¹_* G`. -/
  coeff_sigma_eq_one_of_birationalInverseTransform :
    ∀ (hf : IsBirationalMorphism f) (P : Mori.PrimeDivisor Y),
      (birationalInverseTransform f hf G).coeff P ≠ 0 → sigma.coeff P = 1

end MMP.BCHM

end
