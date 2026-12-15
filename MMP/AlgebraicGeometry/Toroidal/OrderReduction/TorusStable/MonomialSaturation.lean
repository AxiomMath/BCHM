module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanSaturationPullback
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux

/-!
# The monomial saturation of a torus-stable clean ideal is torus-stable

Let a smooth group `k`-scheme `G` (in [ATW20], a split torus `T = 𝔾ₘⁿ`) act on a log smooth
`B`-scheme `(W, D_W, f)` (`IsLogAction`), with action `act` and projection `pr : G × W ⟶ W`. If an
ideal sheaf `L ⊆ 𝒪_W` is `G`-stable, `act* L · 𝒪 = pr* L · 𝒪`, and logarithmically clean
(`IsLogClean`), then its monomial saturation `ℳ(L)` (`monomialSaturation`) is `G`-stable.

Both `act` and `pr` are smooth, and they induce the same log smooth `B`-scheme structure on
`G × W`, since `f ∘ act = f ∘ pr` and `act⁻¹(D_W) = pr⁻¹(D_W)`. For a logarithmically clean ideal
the monomial saturation commutes with smooth pullback (`IsTestMorphism.monomialSaturation_comap`),
so `act* ℳ(L) · 𝒪 = ℳ(act* L · 𝒪) = ℳ(pr* L · 𝒪) = pr* ℳ(L) · 𝒪`.

## Main results

* `comap_smul_monomialSaturation_eq_comap_snd`: the monomial saturation of a `G`-stable
  logarithmically clean ideal is `G`-stable.

## Implementation notes

* As in `IsLogAction`, the action is a `CategoryTheory.ModObj G (Over.mk (f ≫ s_B))` structure,
  `act` is `ModObj.smul`, `pr` is `CartesianMonoidalCategory.snd`, and `G`-stability of an ideal
  sheaf `𝒥` is `𝒥.comap act = 𝒥.comap pr`.
* The torus is replaced by any group object `G` of `Over (Spec k)` that is smooth over `k`: only
  the smoothness of `pr` and of `act` is needed.
* [ATW20] assumes `L` balanced (`IsBalanced`). Only logarithmic cleanness, the first component of
  balancedness, is needed, so it is the hypothesis; a balanced ideal is in particular
  logarithmically clean.
* [ATW20] works over `ℂ`; the base field is an algebraically closed field of characteristic zero,
  as in `IsTestMorphism.monomialSaturation_comap`.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization
  of ideals*, arXiv:2003.03659
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- **The monomial saturation of a stable clean ideal is stable.** Let a smooth group `k`-scheme
`G` act on the log smooth `B`-scheme `(W, D_W, f)`, with action `act` and projection
`pr : G × W ⟶ W`. If the ideal sheaf `L` on `W` is logarithmically clean and `G`-stable,
`act* L · 𝒪 = pr* L · 𝒪`, then its monomial saturation is `G`-stable:
`act* ℳ(L) · 𝒪 = pr* ℳ(L) · 𝒪`. -/
@[mmp "lem_tzn1_al_monomial_part_stable"]
public theorem comap_smul_monomialSaturation_eq_comap_snd {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (G : Over (Spec (.of k))) [GrpObj G] [Smooth G.hom] [ModObj G (Over.mk (f ≫ sB))]
    (hact : IsLogAction G sB f DW) {L : W.IdealSheafData} (hL : IsLogClean sB f DW L)
    (hLs : L.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      L.comap (snd G (Over.mk (f ≫ sB))).left) :
    (monomialSaturation sB f DW L).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      (monomialSaturation sB f DW L).comap (snd G (Over.mk (f ≫ sB))).left := by
  haveI hsnd : Smooth (snd G (Over.mk (f ≫ sB))).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux G _
  haveI hshear := Helpers_lem_tzn1_qt_normalized_blowup_action.isIso_lift_fst_smul_aux G
    (Over.mk (f ≫ sB))
  haveI hshearL : IsIso (lift (fst G (Over.mk (f ≫ sB)))
      (ModObj.smul (M := G) (X := Over.mk (f ≫ sB)))).left :=
    (Over.forget (Spec (.of k))).map_isIso (lift (fst G (Over.mk (f ≫ sB)))
      (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))))
  have hsmul_eq : (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      (lift (fst G (Over.mk (f ≫ sB)))
        (ModObj.smul (M := G) (X := Over.mk (f ≫ sB)))).left ≫
        (snd G (Over.mk (f ≫ sB))).left := by
    rw [← Over.comp_left, lift_snd]
  haveI hsmul : Smooth (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := by
    rw [hsmul_eq]
    infer_instance
  have h1 := (IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := f) (DW := DW)
    (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left).monomialSaturation_comap hW hL
  have h2 := (IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := f) (DW := DW)
    (snd G (Over.mk (f ≫ sB))).left).monomialSaturation_comap hW hL
  rw [← h1, ← h2, hact.smul_comp, hact.comap_eq, hLs]

end MMP
