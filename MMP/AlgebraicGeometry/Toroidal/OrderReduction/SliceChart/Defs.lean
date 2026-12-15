module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction

/-!
# Slice charts of torus actions on log smooth schemes

Let `(B, D_B)` be an SNC base over a field `k`, with structure morphism `sB : B → Spec k`, and let
a torus `T` act on a log smooth `B`-scheme `(W, D_W, f)`. A *slice chart* of `(W, T)` is a log
smooth `B`-scheme `(S, D_S, f_S)` (`IsLogSmoothOver`) together with an étale morphism
`ρ : T × S → W` such that, writing `pr_S : T × S → S` for the second projection, `ρ` is
`T`-equivariant for the action `t · (u, s) = (t u, s)` of `T` on `T × S`, `f ∘ ρ = f_S ∘ pr_S`, and
`ρ⁻¹(D_W) = T × D_S`.

## Main definitions

* `SliceChart`: the slice charts of a `k`-scheme `W`, with structure morphism `f : W → B` and
  boundary `D_W`, acted on by a monoid `k`-scheme `G`.

## Implementation notes

* The acting object is an arbitrary monoid object `G` of the category of `k`-schemes
  `Over (Spec k)`, acting on `W` (viewed over `Spec k` through `f ≫ sB`) by a
  `CategoryTheory.ModObj` structure; the split torus `T = 𝔾ₘⁿ` is a special case.
* The product `T × S` is the tensor product `G ⊗ S` in `Over (Spec k)` (the fibre product over
  `Spec k`), with `S` viewed over `Spec k` through `f_S ≫ sB`, and `pr_S` is
  `CategoryTheory.CartesianMonoidalCategory.snd`. The chart `ρ` is a morphism of `k`-schemes. The
  translation action on `G ⊗ S` is `(α_ G G S).inv ≫ μ ▷ S`, and equivariance of `ρ` is the
  equation `(α_ G G S).inv ≫ μ ▷ S ≫ ρ = G ◁ ρ ≫ act`, where `μ` is `CategoryTheory.MonObj.mul` and
  `act` is `CategoryTheory.ModObj.smul`.
* Preimages of closed subschemes are scheme-theoretic: `T × D_S` is the preimage `pr_S⁻¹(D_S)`, so
  `ρ⁻¹(D_W) = T × D_S` is the equation `D_W.comap ρ = D_S.comap pr_S`.
* `SliceChart` does not require the action of `G` on `W` to be an action on the log `B`-scheme
  `(W, D_W, f)` (`IsLogAction`), `(W, D_W, f)` to be log smooth (`IsLogSmoothOver`), or
  `(B, D_B)` to be an SNC base (`IsSNCBase`).

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*],
  arXiv:2007.13846
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- A *slice chart* of the `k`-scheme `W` with an action of the monoid `k`-scheme `G`: a log smooth
`B`-scheme `(S, D_S, f_S)` with an étale `G`-equivariant morphism of `k`-schemes `ρ : G × S → W`,
where `G` acts on `G × S` by translation on the first factor, such that `f ∘ ρ = f_S ∘ pr_S` and
`ρ⁻¹(D_W) = G × D_S`. -/
@[mmp "def_tzn1_al_slice_chart"]
public structure SliceChart {k : Type u} [Field k] {B W : Scheme.{u}}
    (G : Over (Spec (.of k))) [MonObj G] (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B)
    (f : W ⟶ B) [ModObj G (Over.mk (f ≫ sB))] (DW : W.IdealSheafData) where
  /-- The slice `S`. -/
  S : Scheme.{u}
  /-- The structure morphism `f_S : S → B`. -/
  fS : S ⟶ B
  /-- The boundary `D_S` of the slice. -/
  DS : S.IdealSheafData
  /-- The slice `(S, D_S, f_S)` is a log smooth `B`-scheme. -/
  isLogSmoothOver : IsLogSmoothOver sB DB fS DS
  /-- The chart `ρ : G × S → W`, a morphism of `k`-schemes. -/
  ρ : G ⊗ Over.mk (fS ≫ sB) ⟶ Over.mk (f ≫ sB)
  /-- The chart is étale. -/
  etale : Etale ρ.left
  /-- The chart is `G`-equivariant, for `G` acting on `G × S` by translation on the first
  factor: `ρ (t u, s) = t · ρ (u, s)`. -/
  smul_comp : (α_ G G (Over.mk (fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (fS ≫ sB)) ≫ ρ =
    (G ◁ ρ) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB))
  /-- The chart lies over `B`: `f ∘ ρ = f_S ∘ pr_S`. -/
  comp_eq : ρ.left ≫ f = (snd G (Over.mk (fS ≫ sB))).left ≫ fS
  /-- The chart pulls the boundary back to the product boundary: `ρ⁻¹(D_W) = G × D_S`. -/
  comap_eq : DW.comap ρ.left = DS.comap (snd G (Over.mk (fS ≫ sB))).left

attribute [instance] SliceChart.etale

end MMP

end
