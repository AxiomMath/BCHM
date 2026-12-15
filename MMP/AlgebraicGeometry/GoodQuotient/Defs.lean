module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections

/-!
# Good quotients by diagonalizable group actions

Let the diagonalizable group $T = \operatorname{Spec} k[M]$ (for a split torus, $M = ℤ^n$) act on
a $k$-scheme $X$ by $a : T × X → X$. A *good quotient* of $X$ by $T$ is an affine morphism
$π : X → Y$ which is $T$-invariant, $π ∘ a = π ∘ \mathrm{pr}_2$, and such that for every affine
open $V ⊆ Y$ the pullback map $𝒪_Y(V) → 𝒪_X(π^{-1} V)$ is an isomorphism onto the ring of
invariant sections $𝒪_X(π^{-1} V)_0$. Since $π$ is affine, $π^{-1} V = \operatorname{Spec} R$ is
affine, and it is $T$-stable because $π$ is invariant; the condition says $𝒪_Y(V) ≅ R_0$.

## Main definitions

* `IsGoodQuotient`: the morphism $π : X → Y$ is a good quotient of $X$ by the action of
  $\operatorname{Spec} k[M]$.

## Implementation notes

* The acting group is $\operatorname{Spec} k[M]$ over $\operatorname{Spec} k$ for any commutative
  monoid $M$, acting through a `CategoryTheory.ModObj` structure, as in `homogeneousSections`;
  the torus is $M = ℤ^n$.
* The target $Y$ is any scheme and $π$ a morphism of schemes $X → Y$; no structure of $Y$ over $k$
  is required.
* "An isomorphism onto $R_0$" is stated as: `AlgebraicGeometry.Scheme.Hom.app` of $π$ at $V$ is
  injective and its range is `homogeneousSections` of degree $0$ on the preimage of $V$.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

/-- Let $T = \operatorname{Spec} k[M]$ act on the $k$-scheme $X$ by $a : T × X → X$. A morphism
of schemes $π : X → Y$ is a *good quotient* of $X$ by $T$ if it is affine, satisfies
$π ∘ a = π ∘ \mathrm{pr}_2$, and for every affine open $V ⊆ Y$ the map $𝒪_Y(V) → 𝒪_X(π^{-1} V)$
is injective with image the invariant sections `homogeneousSections` of degree $0$. -/
@[mmp "def_tzn1_qt_good_quotient"]
public def IsGoodQuotient {k : Type u} [Field k] (M : Type u) [AddCommMonoid M]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} (π : X.left ⟶ Y) : Prop :=
  IsAffineHom π ∧
  (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := X)).left
      ≫ π =
    (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ π ∧
  ∀ V : Y.Opens, IsAffineOpen V →
    Function.Injective (π.app V) ∧
      Set.range (π.app V) = (homogeneousSections (0 : M) X (π ⁻¹ᵁ V) : Set Γ(X.left, π ⁻¹ᵁ V))

end MMP

end
