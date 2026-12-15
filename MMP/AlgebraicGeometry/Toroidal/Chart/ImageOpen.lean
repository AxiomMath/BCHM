module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs

/-!
# The image of a toroidal chart in `X_σ` is open

Let `f : X ⟶ B` be a morphism of schemes over a field `k`, and let `c : ToroidalChart sB DB f DX x`
be a toroidal chart of `f` with respect to `(D_X, D_B)` at a point `x`, with cone `(σ, φ)` and
étale morphism `c.c : c.W ⟶ X_σ ×_{𝔸^n} c.V`. Then the image `pr_{X_σ}(c.c(c.W))` is an open
subset of `X_σ`.

The morphism `c.c` is étale, and the projection `X_σ ×_{𝔸^n} c.V → X_σ` is the base change of the
smooth morphism `c.V → 𝔸^n` given by `c.isSNCChart`, hence smooth. Both are flat and locally of
finite presentation, hence open maps, and so is their composite.

## Main results

* `ToroidalChart.isOpen_range_c_fst`: the image of `W` under `c ≫ pullback.fst _ _` is open in
  `X_σ`.

## Implementation notes

* `pr_{X_σ}` is the first projection `pullback.fst` of the fibre product, and the image of `W`
  is `Set.range` of the underlying map of `c ≫ pullback.fst _ _`.
* The standing assumptions of Abramovich–Karu — `(B, D_B)` an snc pair, `X` a normal variety,
  `D_X` reduced and `x` a closed point — are not needed and are omitted. The base field is an
  arbitrary field `k` in place of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

private lemma isOpen_range_etale_comp_fst {W Y Z S : Scheme.{u}} {g : Y ⟶ S} {h : Z ⟶ S}
    (c : W ⟶ pullback g h) [Etale c] [Smooth h] :
    IsOpen (Set.range (c ≫ pullback.fst g h).base) := by
  haveI : Smooth (pullback.fst g h) := inferInstance
  haveI : Flat (c ≫ pullback.fst g h) := inferInstance
  haveI : LocallyOfFinitePresentation (c ≫ pullback.fst g h) := inferInstance
  haveI : UniversallyOpen (c ≫ pullback.fst g h) := UniversallyOpen.of_flat _
  exact (Scheme.Hom.isOpenMap (c ≫ pullback.fst g h)).isOpen_range

/-- **The image of a toroidal chart in `X_σ` is open.** For a toroidal chart `c` of `f : X ⟶ B`
with respect to `(D_X, D_B)` at `x`, with cone `(c.σ, c.φ)` and étale morphism
`c.c : c.W ⟶ X_σ ×_{𝔸^n} c.V`, the image `pr_{X_σ}(c.c(c.W))` is open in `X_σ`. -/
@[mmp "lem_tsr_wsc_chart_image_open"]
public theorem ToroidalChart.isOpen_range_c_fst {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X} {x : X}
    (c : ToroidalChart sB DB f DX x) :
    IsOpen (Set.range (c.c ≫ pullback.fst _ _).base) := by
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  haveI := c.etale_c
  haveI := c.isSNCChart.smooth
  exact isOpen_range_etale_comp_fst c.c

end MMP
