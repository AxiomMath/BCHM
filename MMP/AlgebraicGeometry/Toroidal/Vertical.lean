module
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Vertical
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor

/-!
# Vertical toroidal morphisms

Let $B$ be a smooth variety with a reduced simple normal crossings divisor $D_B$ and $f : X \to B$
a dominant morphism from a normal variety $X$. The morphism $f$ is *vertical toroidal over
$(B, D_B)$* if every closed point of $X$ has a toroidal chart (`ToroidalChart`) of $f$ with respect
to $(f^{-1}(D_B)_{red}, D_B)$ (`Mori.preimageDivisor`) whose cone is vertical
(`PointedCone.IsVertical`).

A toroidal chart of $f$ at a point $x$ of $X$ consists of a simple normal crossings chart of
$(B, D_B)$ at $f(x)$ with $n$ coordinates, a lattice $N$, a cone $\sigma$ in $N_{\mathbb{R}}$ and a
homomorphism $\varphi : N \to \mathbb{Z}^n$; the pair $(\sigma, \varphi)$ is called the cone of the
chart. The cone is vertical if the primitive generator of every ray of $\sigma$ is sent by
$\varphi$ to a positive multiple of a standard basis vector of $\mathbb{Z}^n$, and every standard
basis vector occurs.

## Main definitions

* `IsVerticalToroidal`: the morphism $f$ is vertical toroidal over $(B, D_B)$.

## Implementation notes

* The divisor $f^{-1}(D_B)_{red}$ is the divisorial part of the preimage of the support of $D_B$,
  given by `Mori.preimageDivisor`.
* The cone $\sigma$ lives in $N_{\mathbb{R}} = \mathbb{R} \otimes_{\mathbb{Z}} N$, and its rays are
  taken with respect to the evaluation pairing `LinearMap.id` of the dual
  $\operatorname{Hom}(N, \mathbb{Z})$.
* `IsVerticalToroidal` does not require $B$ to be smooth, $D_B$ to be a reduced simple normal
  crossings divisor, $X$ to be normal or $f$ to be dominant.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- The morphism `f : X ⟶ B` is *vertical toroidal over $(B, D_B)$*, where $D_B$ is `DB`, if every
closed point of `X` has a toroidal chart of `f` with respect to $(f^{-1}(D_B)_{red}, D_B)$ whose
cone $(\sigma, \varphi)$ is vertical. -/
@[expose, mmp "def_tsr_vertical_toroidal"]
public def IsVerticalToroidal {k : Type u} [Field k] {X B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (DB : Divisor B) (f : X ⟶ B) : Prop :=
  ∀ x ∈ closedPoints X, ∃ c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x,
    letI := c.addCommGroup
    PointedCone.IsVertical
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (𝕜 := ℝ) c.σ c.φ

end MMP
