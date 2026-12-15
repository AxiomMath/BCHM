module
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAction
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphism
import all MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction
import all MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAction
import all MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphism

/-!
# Toroidal actions are actions by toroidal automorphisms

Let a group `k`-scheme `G` act on a `k`-scheme `W` carrying a closed subscheme `D_W`, and let `w`
be a closed point of `W` with stabilizer `G_w` (`pointStabilizer`). Each `g ∈ G_w` acts on `W` by
an automorphism fixing `w`. Write `𝔪` for the maximal ideal of the henselization `𝒪^h_{W,w}` and
`𝔞` for the sum of the branches of `D_W` at `w`. The log stratum germ is
`C_w = Spec 𝒪^h_{W,w} ⧸ 𝔞`, and its cotangent space `𝔪_{C_w} ⧸ 𝔪_{C_w}^2` is `𝔪 ⧸ (𝔪^2 + 𝔞)`,
compatibly with the action of every `g ∈ G_w` that fixes each branch. Hence the action is toroidal
at `w` (`IsToroidalActionAt`) if and only if every `g ∈ G_w` is toroidal at `w` with respect to
`D_W` (`IsToroidalEndomorphismAt`).

## Main results

* `isToroidalActionAt_iff_forall_isToroidalEndomorphismAt`: the action of `G` is toroidal at the
  `k`-point `x` if and only if, for every `g` in the stabilizer of `x`, the action map of `g` is a
  toroidal endomorphism of `W` at `w = x(∗)` with respect to `D_W`.

## Implementation notes

* Abramovich and Karu take `G` to be a torus `T` or a finite subgroup of it, acting on a log
  smooth `B`-scheme `(W, D_W, f)`. The equivalence only compares the two definitions at one point,
  so it holds for any group `k`-scheme `G` acting on any `k`-scheme `p : W ⟶ Spec k` and any
  closed subscheme `D_W`; none of these assumptions is a hypothesis.
* As in `IsSimpleActionAt`, the closed point `w` is the image `x(∗)` of a `k`-point `x`, and `g`
  acts on `W` by `(lift (toUnit _ ≫ g) (𝟙 _) ≫ ModObj.smul).left`. That this map fixes `w` is
  deduced from `g ∈ G_x` inside the statement, by the same argument as in `IsSimpleActionAt`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-- The action of a group `k`-scheme `G` on the `k`-scheme `p : W ⟶ Spec k` is toroidal at the
`k`-point `x` with respect to `D_W` if and only if every `g` in the stabilizer `G_x` acts on `W` by
an endomorphism that is toroidal at `w = x(∗)` with respect to `D_W`. -/
@[mmp "lem_tzn1_qt_toroidal_via_automorphisms"]
public theorem isToroidalActionAt_iff_forall_isToroidalEndomorphismAt {k : Type u} [Field k]
    (G : Over (Spec (.of k))) [GrpObj G] {W : Scheme.{u}} (p : W ⟶ Spec (.of k))
    [ModObj G (Over.mk p)] (DW : W.IdealSheafData) (x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk p) :
    IsToroidalActionAt G p DW x ↔
      ∀ (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hgx : g ∈ pointStabilizer G (Over.mk p) x),
        IsToroidalEndomorphismAt
          (lift (toUnit (Over.mk p) ≫ g) (𝟙 _) ≫ ModObj.smul (M := G) (X := Over.mk p)).left DW
          (x.left (IsLocalRing.closedPoint k)) (by
            rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hgx
            have hx : x ≫ lift (toUnit (Over.mk p) ≫ g) (𝟙 _) ≫
                ModObj.smul (M := G) (X := Over.mk p) = x := by
              rw [← Category.assoc, comp_lift, ← Category.assoc,
                Subsingleton.elim (x ≫ toUnit _) (𝟙 _)]
              simpa using hgx
            conv_rhs => rw [← hx]
            rfl) := by
  unfold IsToroidalActionAt IsSimpleActionAt
  simp only [IsToroidalEndomorphismAt]
  constructor
  · rintro ⟨hs, ht⟩ g hgx Rh i1 i2 i3 i4 σ hσ
    refine ⟨@hs g hgx Rh i1 i2 i3 i4 σ hσ, fun a ha => ?_⟩
    have := @ht g hgx Rh i1 i2 i3 i4 σ hσ a ha
    rwa [← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup] at this
  · intro h
    refine ⟨fun g hgx Rh i1 i2 i3 i4 σ hσ => (@h g hgx Rh i1 i2 i3 i4 σ hσ).1,
      fun g hgx Rh i1 i2 i3 i4 σ hσ a ha => ?_⟩
    have := (@h g hgx Rh i1 i2 i3 i4 σ hσ).2 a ha
    rwa [← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup]

end MMP
