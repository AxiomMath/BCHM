module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily

/-!
# General ample `ℚ`-divisors

Let `π : X ⟶ U` be a morphism from a normal variety `X` and let `(f_j, Σ_j, G_j)_{j ∈ J}` be a
family of log resolution triples on `X` (`BCHM.LogResolutionTriple`). A `ℚ`-divisor `A` on `X`
is a *general ample `ℚ`-divisor over `U`* with respect to `(f_j, Σ_j, G_j)_{j ∈ J}` if the family
consisting of `A` alone is a general family of ample `ℚ`-divisors over `U` with respect to
`(f_j, Σ_j, G_j)_{j ∈ J}` (`BCHM.IsGeneralAmpleFamily`).

## Main definitions

* `BCHM.IsGeneralAmpleDivisor`: a general ample `ℚ`-divisor over `U` with respect to a family of
  triples.

## Implementation notes

A one-element family is indexed by `Unit`, and a family of triples by an arbitrary type. That `π`
is proper and `U` is a normal variety is not needed to state `BCHM.IsGeneralAmpleDivisor`, and is
not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1, after Definition 1.1.4
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A `ℚ`-divisor `A` on `X` is a *general ample `ℚ`-divisor over `U`* with respect to the
triples `T j = (f_j, Σ_j, G_j)` if the one-element family `(A)` is a general family of ample
`ℚ`-divisors over `U` with respect to the triples `T j`. -/
@[mmp "def_bcv_general_ample_divisor"]
public abbrev IsGeneralAmpleDivisor {k : Type u} [Field k] {X U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (π : X ⟶ U)
    {J : Type*} (T : J → LogResolutionTriple sX) (A : QDivisor X) : Prop :=
  IsGeneralAmpleFamily sX π T (fun _ : Unit => A)

end MMP.BCHM

end
