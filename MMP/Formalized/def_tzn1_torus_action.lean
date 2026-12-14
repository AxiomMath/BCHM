module
public import MMP.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Torus actions on log smooth schemes over an SNC base

Let `(B, D_B)` be an SNC base over a field `k`, let `(W, D_W, f)` be a log smooth `B`-scheme
(`IsLogSmoothOver`) and let `T = 𝔾ₘⁿ`. An *action of `T` on the log smooth `B`-scheme*
`(W, D_W, f)` is an action `act : T × W → W` of `T` on the `k`-scheme `W` which is an action over
`B`, `f ∘ act = f ∘ pr`, and preserves the boundary, `act⁻¹(D_W) = pr⁻¹(D_W)`, where
`pr : T × W → W` is the projection. A coherent ideal `𝒥 ⊆ 𝒪_W` is *`T`-stable* if
`act* 𝒥 · 𝒪_{T × W} = pr* 𝒥 · 𝒪_{T × W}`; the boundary condition says precisely that the ideal of
`D_W` is `T`-stable.

## Main definitions

* `IsLogAction G sB f DW`: the action of the monoid scheme `G` on the `k`-scheme `W` (a
  `CategoryTheory.ModObj` structure on `W` viewed over `Spec k` through `f ≫ sB`) is an action on
  the log `B`-scheme `(W, D_W, f)`, where `DW` is the ideal sheaf of `D_W`.

## Implementation notes

* The acting object is an arbitrary monoid object `G` of the category of `k`-schemes, with the
  action a `CategoryTheory.ModObj G (Over.mk (f ≫ sB))`; the product `T × W` is the tensor product
  `G ⊗ W` in `Over (Spec k)`, i.e. the fibre product over `Spec k`, `act` is `ModObj.smul` and `pr`
  is `CartesianMonoidalCategory.snd`. The split torus `G = 𝔾ₘⁿ` is a group object of
  `Over (Spec k)`; the conditions use no property of the torus, so products such as `T × 𝔾ₘ` are
  again instances.
* Preimages of closed subschemes are scheme-theoretic: for an ideal sheaf `𝒥` on `W` and
  `g : T × W → W`, the ideal `g* 𝒥 · 𝒪_{T × W}` is `𝒥.comap g`. Hence the boundary condition is
  `D_W.comap act = D_W.comap pr`, and a coherent ideal `𝒥` is `T`-stable exactly when
  `𝒥.comap act = 𝒥.comap pr`, the field `IsLogAction.comap_eq` with `DW` replaced by `𝒥`.
* That `(W, D_W, f)` is log smooth (`IsLogSmoothOver`) and that `(B, D_B)` is an SNC base are not
  part of the definition; as for `IsLogSmoothOver`, they are separate hypotheses.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- An action of the monoid `k`-scheme `G` on the `k`-scheme `W` (viewed over `Spec k` through
`f ≫ sB`) is an *action on the log `B`-scheme* `(W, D_W, f)` if it is an action over `B`,
`f ∘ act = f ∘ pr`, and it preserves the boundary scheme-theoretically,
`act⁻¹(D_W) = pr⁻¹(D_W)`, where `pr : G × W → W` is the projection. -/
@[mmp "def_tzn1_torus_action"]
public structure IsLogAction {k : Type u} [Field k] {B W : Scheme.{u}}
    (G : Over (Spec (.of k))) [MonObj G] (sB : B ⟶ Spec (.of k)) (f : W ⟶ B)
    [ModObj G (Over.mk (f ≫ sB))] (DW : W.IdealSheafData) : Prop where
  /-- The action is an action over `B`: `f ∘ act = f ∘ pr`. -/
  smul_comp : (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left ≫ f =
    (snd G (Over.mk (f ≫ sB))).left ≫ f
  /-- The boundary is stable: `act⁻¹(D_W) = pr⁻¹(D_W)` as closed subschemes of `G × W`. -/
  comap_eq : DW.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
    DW.comap (snd G (Over.mk (f ≫ sB))).left

end MMP
