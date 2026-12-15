module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogStratumGerm
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction

/-!
# Toroidal group actions on log smooth schemes

Let a group `k`-scheme `G` act on a `k`-scheme `W` equipped with a closed subscheme `D_W`, and let
`w ∈ W` be a closed point with stabilizer `G_w` (`pointStabilizer`). If the action is simple at `w`
(`IsSimpleActionAt`), every `g ∈ G_w` acts on the henselization `𝒪^h_{W,w}` by an endomorphism
`g^♯` preserving each branch `𝔭_1, …, 𝔭_k` of `D_W` at `w` (`IdealSheafData.branches`), hence
preserving `𝔭_1 + ⋯ + 𝔭_k`. So `g^♯` descends to the coordinate ring `𝒪^h_{W,w} ⧸ (𝔭_1 + ⋯ + 𝔭_k)`
of the log stratum germ `C_w` (`IdealSheafData.logStratumGerm`), and to its cotangent space
`𝔪_{C_w} ⧸ 𝔪_{C_w}^2`, where `𝔪_{C_w}` is the maximal ideal. The action is *toroidal at `w`* if it
is simple at `w` and every `g ∈ G_w` acts trivially on that cotangent space; it is *toroidal* if it
is toroidal at every closed point.

## Main definitions

* `IsToroidalActionAt G p D_W x`: the action of `G` on `p : W ⟶ Spec k` is toroidal at the
  `k`-point `x` of `W` with respect to `D_W`. The action is toroidal when
  `IsToroidalActionAt G p D_W x` holds for every `k`-point `x`.

## Implementation notes

* The setting is that of `IsSimpleActionAt`: closed points are represented by `k`-points `x`, with
  underlying point `w = x(∗)`, the henselization is any `Rh` satisfying
  `IsLocalRing.IsHenselization`, and `g^♯` on `Rh` is any ring endomorphism `σ` of `Rh` extending
  the stalk endomorphism of `𝒪_{W,w}` induced by `g`.
* Write `I = 𝔭_1 + ⋯ + 𝔭_k = sSup (branches D_W w Rh)` and `π : Rh → Rh ⧸ I`. The maximal ideal
  of `Rh ⧸ I` is `𝔪_{C_w} = π(𝔪_{Rh})`, and the endomorphism induced by `σ` sends `π a` to
  `π (σ a)`. Thus `g` acts trivially on `𝔪_{C_w} ⧸ 𝔪_{C_w}^2` exactly when
  `π (σ a - a) ∈ π(𝔪_{Rh})^2` for every `a ∈ 𝔪_{Rh}`, which is how the condition is stated; this
  avoids constructing the induced endomorphism of `Rh ⧸ I` and needs no locality instance on it.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-- The action of a group `k`-scheme `G` on the `k`-scheme `p : W ⟶ Spec k` is *toroidal at* the
`k`-point `x` of `W`, with respect to a closed subscheme `D_W` of `W`, if it is simple at `x`
(`IsSimpleActionAt`) and the following holds at the underlying point `w` of `x`. Let `Rh` be a
henselization of the stalk `𝒪_{W,w}`, let `𝔭_1, …, 𝔭_k` be the branches of `D_W` at `w` in `Rh`
(`IdealSheafData.branches`) and let `𝔪` be the maximal ideal of `Rh`. For every `g` in the
stabilizer of `x` (`pointStabilizer`) and every ring endomorphism `σ` of `Rh` extending the stalk
endomorphism induced by `g`, and every `a ∈ 𝔪`, the element `σ a - a` lies in
`𝔪^2 + 𝔭_1 + ⋯ + 𝔭_k`; that is, `g` acts trivially on the cotangent space of the log stratum germ
`Spec (Rh ⧸ (𝔭_1 + ⋯ + 𝔭_k))` (`IdealSheafData.logStratumGerm`). -/
@[mmp "def_tzn1_qt_toroidal"]
public def IsToroidalActionAt {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    {W : Scheme.{u}} (p : W ⟶ Spec (.of k)) [ModObj G (Over.mk p)] (DW : W.IdealSheafData)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p) : Prop :=
  IsSimpleActionAt G p DW x ∧
  ∀ (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hgx : g ∈ pointStabilizer G (Over.mk p) x),
    have hg : (lift (toUnit (Over.mk p) ≫ g) (𝟙 _) ≫ ModObj.smul (M := G) (X := Over.mk p)).left
        (x.left (IsLocalRing.closedPoint k)) = x.left (IsLocalRing.closedPoint k) := by
      rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hgx
      have hx : x ≫ lift (toUnit (Over.mk p) ≫ g) (𝟙 _) ≫
          ModObj.smul (M := G) (X := Over.mk p) = x := by
        rw [← Category.assoc, comp_lift, ← Category.assoc,
          Subsingleton.elim (x ≫ toUnit _) (𝟙 _)]
        simpa using hgx
      conv_rhs => rw [← hx]
      rfl
    ∀ (Rh : Type u) [CommRing Rh] [IsLocalRing Rh]
      [Algebra (W.presheaf.stalk (x.left (IsLocalRing.closedPoint k))) Rh]
      [IsLocalRing.IsHenselization (W.presheaf.stalk (x.left (IsLocalRing.closedPoint k)))
        (IsLocalRing.ResidueField (W.presheaf.stalk (x.left (IsLocalRing.closedPoint k)))) Rh]
      (σ : Rh →+* Rh),
      σ.comp (algebraMap (W.presheaf.stalk (x.left (IsLocalRing.closedPoint k))) Rh) =
        (algebraMap (W.presheaf.stalk (x.left (IsLocalRing.closedPoint k))) Rh).comp
          ((W.presheaf.stalkCongr (.of_eq hg.symm)).hom ≫
            (lift (toUnit (Over.mk p) ≫ g) (𝟙 _) ≫
              ModObj.smul (M := G) (X := Over.mk p)).left.stalkMap
                (x.left (IsLocalRing.closedPoint k))).hom →
      ∀ a ∈ IsLocalRing.maximalIdeal Rh,
        Ideal.Quotient.mk
            (sSup (IdealSheafData.branches DW (x.left (IsLocalRing.closedPoint k)) Rh))
            (σ a - a) ∈
          ((IsLocalRing.maximalIdeal Rh).map (Ideal.Quotient.mk
            (sSup (IdealSheafData.branches DW (x.left (IsLocalRing.closedPoint k)) Rh)))) ^ 2

end MMP
