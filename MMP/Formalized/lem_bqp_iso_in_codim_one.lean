module
public import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres

/-!
# A proper birational morphism onto a normal scheme is an isomorphism in codimension one

Let $t : Y \to X$ be a proper birational morphism of integral schemes, with $X$ locally Noetherian
and normal. Then there is an open subset $X^\circ \subseteq X$ containing the generic point of
every prime divisor of $X$ such that $t$ restricts to an isomorphism
$t^{-1}(X^\circ) \to X^\circ$.

## Main results

* `Mori.IsBirationalMorphism.exists_isIso_morphismRestrict_of_isProper`: a proper birational
  morphism onto a locally Noetherian normal integral scheme is an isomorphism over an open subset
  containing the generic point of every prime divisor.

## Implementation notes

In [BCHM] the morphism $t : Y \to X$ is a proper birational morphism of normal varieties. Here
`Mori.IsBirationalMorphism.exists_isIso_morphismRestrict_of_isProper` assumes only that $Y$ and
$X$ are integral, that $X$ is locally Noetherian and normal, and that $t$ is proper and birational
in the sense of `Mori.IsBirationalMorphism`; neither normality of $Y$ nor a ground field is
assumed. Some hypothesis on $Y$ beyond birationality is needed: the projection
$\operatorname{Spec} k[x, \varepsilon]/(x\varepsilon, \varepsilon^2) \to \operatorname{Spec} k[x]$
of $\mathbb{A}^1$ with an embedded point at the origin onto $\mathbb{A}^1$ is finite and
birational, but it is not an isomorphism over any neighbourhood of the origin, which is a prime
divisor of $\mathbb{A}^1$.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **A proper birational morphism onto a normal scheme is an isomorphism in codimension one.**
If `t : Y ⟶ X` is a proper birational morphism of integral schemes with `X` locally Noetherian
and normal, there is an open subset `U` of `X` containing the generic point of every prime
divisor of `X` such that the restriction `t ∣_ U` of `t` over `U` is an isomorphism. -/
@[mmp "lem_bqp_iso_in_codim_one"]
public theorem IsBirationalMorphism.exists_isIso_morphismRestrict_of_isProper
    {X Y : Scheme.{u}} [IsIntegral Y] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {t : Y ⟶ X} [IsProper t] (ht : IsBirationalMorphism t) :
    ∃ U : X.Opens, (∀ P : PrimeDivisor X, P.genericPoint ∈ U) ∧ IsIso (t ∣_ U) := by
  haveI : IsIso (t ∣_ biregularLocus t) := isBiregular_biregularLocus t
  exact ⟨biregularLocus t, fun P =>
    MMP.Spreading.mem_biregularLocus_of_coheight_le_one_of_isNormal t ht
      P.coheight_genericPoint.le, this⟩

end MMP.Mori
