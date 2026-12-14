module

public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Product

/-!
# Products of varieties over an algebraically closed field

If $X$ and $Y$ are varieties over an algebraically closed field $k$, then the fibre product
$X \times_k Y$, with structure morphism $X \times_k Y \to X \to \operatorname{Spec} k$, is again a
variety over $k$.

## Main results

* `isVariety_pullback_of_isAlgClosed`: the fibre product of two varieties over an algebraically
  closed field is a variety.

## Implementation notes

The result holds over an arbitrary algebraically closed field $k$, not only over $\mathbb{C}$.
Algebraic closedness cannot be dropped: over $\mathbb{Q}$, the product
$\operatorname{Spec} \mathbb{Q}(i) \times_{\mathbb{Q}} \operatorname{Spec} \mathbb{Q}(i)$ is a
disjoint union of two points, hence not integral.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MMP

/-- The fibre product `X ×_k Y` of two varieties over an algebraically closed field `k` is a
variety over `k`, with structure morphism `X ×_k Y ⟶ X ⟶ Spec k`. -/
@[mmp "lem_tsr_lib_product_variety"]
public theorem isVariety_pullback_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [IsVariety k f] [IsVariety k g] :
    IsVariety k (pullback.fst f g ≫ f) :=
  AlgebraicGeometry.isVariety_pullback k f g

end MMP
