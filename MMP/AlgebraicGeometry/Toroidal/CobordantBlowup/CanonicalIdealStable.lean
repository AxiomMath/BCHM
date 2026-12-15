module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback

/-!
# Canonical ideals are torus-stable

Let `k` be a field, `B` a `k`-scheme, and `G` a monoid `k`-scheme, such as the split torus
`𝔾ₘⁿ` over `k` for some `n ≥ 0`, acting on a log smooth `B`-scheme `(W, D_W, f)` with action
`act : G × W → W` and projection `pr : G × W → W`. Give `G × W` the log `B`-scheme structure
pulled back along the smooth morphism `pr`: boundary `pr⁻¹(D_W)_red` and structure morphism
`f ∘ pr`. If `𝒥` assigns to each log `B`-scheme `(Y, D_Y, f_Y)` an ideal sheaf `𝒥(Y) ⊆ 𝒪_Y`,
and `𝒥(G × W)` is the pullback of `𝒥(W)` along both `act` and `pr`, then `𝒥(W)` is `G`-stable:
`act* 𝒥(W) · 𝒪_{G × W} = pr* 𝒥(W) · 𝒪_{G × W}`.

## Main results

* `comap_smul_eq_comap_snd_of_canonical`: an ideal assignment compatible with pullback along the
  action and the projection takes a `G`-stable value on `W`.

## Implementation notes

* An assignment of coherent ideals is modelled as a function `𝒥` taking a scheme `Y`, a structure
  morphism `f_Y : Y ⟶ B` and a boundary `D_Y : Y.IdealSheafData` to an ideal sheaf on `Y`. The
  pullback `g* 𝒥 · 𝒪` of an ideal sheaf along `g` is
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`, and `G`-stability of `𝒥(W)` is the equation
  `𝒥(W).comap act = 𝒥(W).comap pr`.
* `comap_smul_eq_comap_snd_of_canonical` assumes neither that `act⁻¹(D_W) = pr⁻¹(D_W)` nor that
  `(W, D_W, f)` is log smooth. These conditions make `act` and `pr` induce the same log smooth
  structure on `G × W`, and `𝒥(G × W)` is taken with respect to the structure induced by `pr`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- If an ideal assignment `𝒥` on log `B`-schemes satisfies `𝒥(G × W) = act* 𝒥(W) · 𝒪` and
`𝒥(G × W) = pr* 𝒥(W) · 𝒪`, where `G × W` carries the boundary `pr⁻¹(D_W)_red` and the structure
morphism `f ∘ pr`, then `𝒥(W)` is `G`-stable: `act* 𝒥(W) · 𝒪 = pr* 𝒥(W) · 𝒪`. -/
@[mmp "lem_tzn1_canonical_is_stable"]
public theorem comap_smul_eq_comap_snd_of_canonical {k : Type u} [Field k] {B W : Scheme.{u}}
    (G : Over (Spec (.of k))) [MonObj G] (sB : B ⟶ Spec (.of k)) (f : W ⟶ B)
    [ModObj G (Over.mk (f ≫ sB))] (DW : W.IdealSheafData)
    (𝒥 : ∀ {Y : Scheme.{u}}, (Y ⟶ B) → Y.IdealSheafData → Y.IdealSheafData)
    (h_smul : 𝒥 ((snd G (Over.mk (f ≫ sB))).left ≫ f)
        (DW.comap (snd G (Over.mk (f ≫ sB))).left).radical =
      (𝒥 f DW).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left)
    (h_snd : 𝒥 ((snd G (Over.mk (f ≫ sB))).left ≫ f)
        (DW.comap (snd G (Over.mk (f ≫ sB))).left).radical =
      (𝒥 f DW).comap (snd G (Over.mk (f ≫ sB))).left) :
    (𝒥 f DW).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      (𝒥 f DW).comap (snd G (Over.mk (f ≫ sB))).left := by
  exact h_smul.symm.trans h_snd

end MMP
