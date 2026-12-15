module
public import MMP.AlgebraicGeometry.Toroidal.Embedding.BoundaryDivisor
public import MMP.AlgebraicGeometry.Toroidal.Defs

/-!
# Toroidal embeddings

Let `k` be a field, `X` a `k`-scheme with structure morphism `sX : X ⟶ Spec k`, and `U ⊆ X` an
open subset. Write `D_U` for the boundary divisor `Mori.boundaryDivisor U` of `U`. The open subset
`U` is a *toroidal embedding* if the support of `D_U` is `X ∖ U` and `sX` is toroidal with respect
to `(D_U, 0)` in the sense of `IsToroidal`, where `Spec k` carries the zero divisor.

Since the support of a divisor is a union of prime divisors, the complement `X ∖ U` of a toroidal
embedding is of pure codimension one.

## Main definitions

* `IsToroidalEmbedding sX U`: an open subset `U` of a `k`-scheme `X` with structure morphism
  `sX` is a toroidal embedding.

## Implementation notes

* [KKMS73] defines toroidal embeddings over `ℂ`; `IsToroidalEmbedding` is stated over an arbitrary
  field `k`.
* Toroidality of `sX` is the notion of toroidal morphism of [AK00].
* The condition that `X ∖ U` is the support of `D_U` is the equality of closed subsets
  `(boundaryDivisor U).supp = U.compl`.
* `Spec k` is regarded as a `k`-scheme via `𝟙 (Spec k)`.
* [KKMS73] requires `X` to be a normal variety; normality of `X` is not part of
  `IsToroidalEmbedding`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73]
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP

open MMP.Mori

/-- The open subset `U` of a `k`-scheme `X` (structure morphism `sX : X ⟶ Spec k`) is a
*toroidal embedding* if `X ∖ U` is the support of the boundary divisor `D_U` of `U` and `sX`
is toroidal with respect to `(D_U, 0)`, where `Spec k` carries the zero divisor. -/
@[mmp "def_tsr_toroidal_embedding"]
public structure IsToroidalEmbedding {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (U : X.Opens) : Prop where
  /-- The complement `X ∖ U` is the support of the boundary divisor `D_U`. -/
  supp_boundaryDivisor : (boundaryDivisor U).supp = U.compl
  /-- The structure morphism is toroidal with respect to `(D_U, 0)`. -/
  isToroidal : IsToroidal (𝟙 (Spec (.of k))) 0 sX (boundaryDivisor U)

end MMP

end
