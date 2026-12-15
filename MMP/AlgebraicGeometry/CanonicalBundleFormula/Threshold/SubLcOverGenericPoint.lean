module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver

/-!
# Sub-log-canonicity over the generic point of the base

Let `f : X ⟶ Y` be a dominant morphism with `X` a normal variety over a field `k`, let `K_X` be a
canonical divisor of `X` and `B` an `ℝ`-divisor on `X` with `K_X + B` `ℝ`-Cartier. The pair
`(X, B)` is *sub-lc over the generic point of `Y`* if there is a non-empty open `U ⊆ Y` such that
`(X, B|_{f⁻¹(U)})` is sub-lc over `U`.

## Main definitions

* `Flips.IsSubLcOverGenericPoint`: the pair `(X, B)` is sub-lc over the generic point of `Y`.

## Implementation notes

The open `U` is required to have non-empty preimage `f⁻¹(U)`, which is what `Flips.IsSubLcOver`
needs; for a dominant `f` this is equivalent to `U` being non-empty, so dominance of `f` is not an
argument of the definition. The restriction `B|_{f⁻¹(U)}` is `Mori.DivisorWithCoeffs.restrictOpen`.
The condition that `K_X + B` is `ℝ`-Cartier is a conjunct of the definition rather than a
hypothesis of it.

## References

* O. Fujino, S. Mori, *A canonical bundle formula*, J. Differential Geom. 56 (2000), §4
* F. Ambro, *Shokurov's boundary property*, J. Differential Geom. 67 (2004), §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Let `f : X ⟶ Y` be a morphism with `X` a normal variety, `K` a canonical divisor of `X` of
dimension `n` and `B` an `ℝ`-divisor on `X` with `K + B` `ℝ`-Cartier. The pair `(X, B)` is
*sub-lc over the generic point of `Y`* if there is an open `U ⊆ Y` with `f⁻¹(U)` non-empty such
that `(X, B|_{f⁻¹(U)})` is sub-lc over `U`. -/
@[mmp "def_cbf_sub_lc_generic"]
public def IsSubLcOverGenericPoint {Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) (K : Divisor X)
    (B : RDivisor X) : Prop :=
  IsCartierCombination (Divisor.toRDivisor K + B) ∧
    ∃ (U : Y.Opens) (_ : Nonempty (f ⁻¹ᵁ U)),
      IsSubLcOver sX f U n K (B.restrictOpen (f ⁻¹ᵁ U))

end MMP.Flips
