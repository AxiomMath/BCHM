module
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward

/-!
# Push-forward of a pull-back through a common resolution

Let $\pi \colon X \to U$ and $\pi_Y \colon Y \to U$ be projective morphisms of normal varieties,
$\varphi \colon X \dashrightarrow Y$ a birational contraction over $U$ and $(W, p, q)$ a common
resolution of $\varphi$. For an $\mathbb{R}$-Cartier divisor $D$ on $X$, the push-forward along $q$
of the pull-back $p^* D$ is the push-forward of $D$ along $\varphi$: $q_* (p^* D) = \varphi_* D$.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback`:
  $q_* (p^* D) = \varphi_* D$.

## Implementation notes

The $\mathbb{R}$-Cartier hypothesis on $D$ is carried by the pull-back $p^* D$
(`Flips.IsRCartierPullback`), which contains a presentation of $D$ as a real combination of Cartier
divisors. No hypothesis is put on the base $U$.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- Let $\varphi \colon X \dashrightarrow Y$ be a birational contraction over $U$ of normal
varieties, $(W, p, q)$ a common resolution of $\varphi$ and $D$ an $\mathbb{R}$-Cartier divisor on
$X$ with pull-back $D' = p^* D$. Then $q_* (p^* D) = \varphi_* D$. -/
@[mmp "lem_bcv_model_pushforward_pullback"]
public theorem IsBirationalContractionOver.transformDivisor_of_isRCartierPullback
    {k : Type u} [Field k] {X Y U W : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian W] [IsNormal W]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    (hφ : IsBirationalContractionOver π πY φ) (hpq : IsCommonResolution sX sY φ p q)
    {D : RDivisor X} {D' : RDivisor W} (hD : IsRCartierPullback p D D') :
    Mori.RationalMap.transformDivisor q.toRationalMap D' =
      Mori.RationalMap.transformDivisor φ D := by
  have hWp : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  have : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  rw [hpq.transformDivisor_snd_eq hX hY hφ D',
    MMP.Flips.transformDivisor_of_isRCartierPullback hX hWp hpq.isBirationalMorphism_fst hD]

end MMP.BCHM.RationalMap
