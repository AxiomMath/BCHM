module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PseudoEffectiveBoundaries
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective

/-!
# Log canonical boundaries with a given ample model

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective varieties, `V` an affine
subspace of the space of Weil `ℝ`-divisors on `X`, `A ≥ 0` an `ℝ`-divisor on `X`, and
`ψ : X ⤏ Z` a rational map over `U` to a normal variety `Z` projective over `U`. Then
`𝓐_{ψ,A,π}(V)` is the set of `Δ ∈ 𝓔_{A,π}(V)` for which there is an `ℝ`-Cartier divisor `H` on
`Z` such that `(ψ, H)` is an ample model of `K_X + Δ` over `U`.

## Main definitions

* `BCHM.ampleModelBoundaries`: the set `𝓐_{ψ,A,π}(V)`.

## Implementation notes

The set `𝓔_{A,π}(V)` is `BCHM.pseudoEffectiveBoundaries`, taken with respect to a fixed canonical
divisor `K` of `X` of dimension `n`, which are explicit arguments. The ample-model condition is
`BCHM.RationalMap.IsAmpleModel`, which already contains that `Z` is a normal variety, that
`π_Z : Z ⟶ U` is projective, that `ψ` is a map over `U`, and that `H` is ample over `U`, hence
`ℝ`-Cartier. These conditions on `ψ`, `Z` and `π_Z` are therefore not imposed separately. The
hypotheses that `π` is projective and that `X` and `U` are normal and quasi-projective are not
imposed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition 1.1.4
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The set `𝓐_{ψ,A,π}(V)` of boundaries `Δ ∈ 𝓔_{A,π}(V)` for which the rational map
`ψ : X ⤏ Z`, together with some `ℝ`-Cartier divisor `H` on `Z`, is an ample model of `K + Δ`
over `U` (with `π : X ⟶ U` and `π_Z : Z ⟶ U`), log canonicity being taken with respect to the
canonical divisor `K` of `X` of dimension `n`. -/
@[mmp "def_bcv_cones_ample"]
public def ampleModelBoundaries {k : Type u} [Field k] {X Z U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    (sZ : Z ⟶ Spec (.of k)) (n : ℕ) (K : Divisor X) (π : X ⟶ U) (πZ : Z ⟶ U)
    (ψ : X.RationalMap Z) (A : RDivisor X) (V : Set (RDivisor X)) : Set (RDivisor X) :=
  {Δ ∈ pseudoEffectiveBoundaries sX n K π A V |
    ∃ H : RDivisor Z, RationalMap.IsAmpleModel sX sZ π πZ ψ (Divisor.toRDivisor K + Δ) H}

/-- `Δ` lies in `ampleModelBoundaries` iff it lies in `pseudoEffectiveBoundaries` and some
`ℝ`-Cartier divisor `H` on `Z` makes `(ψ, H)` an ample model of `K + Δ` over `U`. -/
@[simp]
public theorem mem_ampleModelBoundaries_iff {k : Type u} [Field k] {X Z U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    {sZ : Z ⟶ Spec (.of k)} {n : ℕ} {K : Divisor X} {π : X ⟶ U} {πZ : Z ⟶ U}
    {ψ : X.RationalMap Z} {A : RDivisor X} {V : Set (RDivisor X)} {Δ : RDivisor X} :
    Δ ∈ ampleModelBoundaries sX sZ n K π πZ ψ A V ↔
      Δ ∈ pseudoEffectiveBoundaries sX n K π A V ∧
        ∃ H : RDivisor Z, RationalMap.IsAmpleModel sX sZ π πZ ψ (Divisor.toRDivisor K + Δ) H :=
  Iff.rfl

end MMP.BCHM

end
