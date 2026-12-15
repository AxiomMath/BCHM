module
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs

/-!
# Logarithmic derivations relative to a base

Let `f : W ⟶ B` be a morphism of schemes and `D : W.IdealSheafData` an ideal sheaf on `W`. A
derivation $\delta$ of $\mathcal{O}_W$ that vanishes on $f^{-1} \mathcal{O}_B$ is *logarithmic
along `D`* if it maps `D` into itself.

## Main definitions

* `IsLogDerivation D δ`: the derivation `δ` of $\mathcal{O}_W$ relative to `f : W ⟶ B` maps the
  ideal sheaf `D` into itself.

## Implementation notes

* A derivation of $\mathcal{O}_W$ relative to `f : W ⟶ B` is
  `(PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c`: a derivation of the structure
  presheaf into itself, commuting with restrictions and killing the section `f.c.app V b` of
  $\mathcal{O}_W$ over $f^{-1}(V)$ for every open $V \subseteq B$ and every
  $b \in \mathcal{O}_B(V)$. Such a derivation therefore kills every local section of
  $f^{-1} \mathcal{O}_B$. When `B` lies over a field $k$, such a derivation kills the constants $k$
  and is therefore $k$-linear; for $k = \mathbb{C}$ it is a $\mathbb{C}$-derivation.
* A quasi-coherent ideal sheaf is determined by its sections over affine opens, and a derivation
  commutes with restrictions, so `IsLogDerivation D δ` asks for $\delta(D(V)) \subseteq D(V)$ only
  for affine opens $V \subseteq W$.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

/-- A derivation `δ` of $\mathcal{O}_W$ relative to `f : W ⟶ B` is a *logarithmic derivation* along
an ideal sheaf `D` of `W` if it maps `D` into itself: $\delta(D(V)) \subseteq D(V)$ for every
affine open $V \subseteq W$. -/
@[expose, mmp "def_tzn1_log_derivations"]
public def IsLogDerivation {W B : Scheme.{u}} {f : W ⟶ B} (D : W.IdealSheafData)
    (δ : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c) : Prop :=
  ∀ (V : W.affineOpens), ∀ a ∈ D.ideal V, δ.d (X := op V.1) a ∈ D.ideal V

end MMP
