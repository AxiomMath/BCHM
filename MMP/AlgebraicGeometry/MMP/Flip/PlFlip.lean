module

public import MMP.AlgebraicGeometry.MMP.Flip.PlFlippingContraction

/-!
# pl-flips

Let `f : X ⟶ Z` be a pl-flipping contraction of a purely log terminal pair `(X, Δ)`. A *pl-flip* of
`f` is a pair `(f⁺, g)` of a projective morphism `f⁺ : X⁺ ⟶ Z` from a normal variety and a map
`g : X ⤏ X⁺` which is a `(K_X + Δ)`-flip of `f`: a modification of `f` into `f⁺` which is a
morphism in codimension one, with `f⁺` a small birational contraction and `g_*(K_X + Δ)`
`ℝ`-Cartier and `f⁺`-ample.

## Main definitions

* `IsPlFlip`: `(f⁺, g)` is a pl-flip of the pl-flipping contraction `f` of `(X, Δ)`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX`, `sZ`, `sX'` to `Spec k`, for an
arbitrary field `k`, rather than over `k = ℂ`. The normality of `X⁺` is one of the conditions of
the flip `g`.

The canonical divisor `K_X` is not fixed: `g` is asked to be a `(K + Δ)`-flip of `f` for some
canonical divisor `K` of `X`. Two canonical divisors differ by a principal divisor `(φ)`, whose
transform `g_*(φ)` under the birational map `g` is the principal divisor of `φ ∘ g⁻¹`; being
`ℝ`-Cartier and being relatively ample are invariant under adding a principal divisor, so the
condition does not depend on the choice of `K`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.9.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X Z X' : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  (sZ : Z ⟶ Spec (.of k)) (sX' : X' ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian X'] [IsNormal X']
  [CompactSpace X']

/-- Let `f : X ⟶ Z` be a pl-flipping contraction of the purely log terminal pair `(X, Δ)`. The pair
`(f⁺, g)` of a projective morphism `f⁺ : X⁺ ⟶ Z` from a normal variety and a map `g : X ⤏ X⁺` is a
*pl-flip* of `f` if `g` is a `(K_X + Δ)`-flip of `f` into `f⁺`. -/
@[mmp "def_voc_pl_flip"]
public structure IsPlFlip (Δ : RDivisor X) (f : X ⟶ Z) (fp : X' ⟶ Z) (g : X.RationalMap X') :
    Prop where
  /-- `f` is a pl-flipping contraction of `(X, Δ)`. -/
  isPlFlippingContraction : IsPlFlippingContraction sX sZ Δ f
  /-- `f⁺` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective fp
  /-- `g` is a `(K_X + Δ)`-flip of `f` into `f⁺`, for a canonical divisor `K_X` of `X`. -/
  exists_isFlip : ∃ (n : ℕ) (K : Divisor X), K.IsCanonicalDivisor sX n ∧
    IsFlip k sX sZ sX' (Divisor.toRDivisor K + Δ) f fp g

end MMP.BCHM
