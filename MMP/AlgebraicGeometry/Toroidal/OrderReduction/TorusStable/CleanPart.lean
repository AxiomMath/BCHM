module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.Saturation.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.MonomialSaturation
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Resolution.DivisorTupleRestrictionLift

/-!
# The clean part of a torus-stable balanced ideal is torus-stable

Let a smooth group `k`-scheme `G` (for instance a split torus `T = 𝔾ₘⁿ`) act on a log smooth
`B`-scheme `(W, D_W, f)` (`IsLogAction`, `IsLogSmoothOver`), with action `act : G × W → W` and
projection `pr : G × W → W`, and let `L ⊆ 𝒪_W` be a balanced ideal sheaf (`IsBalanced`) which is
`G`-stable, `act* L · 𝒪 = pr* L · 𝒪`. Then the clean part `L^cln = ℳ(L)⁻¹ L` (`cleanPart`) is
`G`-stable.

The monomial saturation `M = ℳ(L)` is invertible and `G`-stable, and `L = M · L^cln`. Extension
of ideals along `act` and `pr` commutes with products and preserves invertibility, so
`(act* M · 𝒪)(act* L^cln · 𝒪) = (pr* M · 𝒪)(pr* L^cln · 𝒪)` with `act* M · 𝒪 = pr* M · 𝒪`
invertible, and cancelling it gives `act* L^cln · 𝒪 = pr* L^cln · 𝒪`.

## Main results

* `comap_smul_cleanPart_eq_comap_snd`: the clean part of a `G`-stable balanced ideal is `G`-stable.

## Implementation notes

* As in `IsLogAction`, the action is a `CategoryTheory.ModObj G (Over.mk (f ≫ s_B))` structure
  in `Over (Spec k)`, `act` is `ModObj.smul`, `pr` is `CartesianMonoidalCategory.snd`, and
  `G`-stability of an ideal sheaf `𝒥` is `𝒥.comap act = 𝒥.comap pr`.
* The group `G` is any group object of `Over (Spec k)` that is smooth over `k`, not only a torus:
  the argument uses only that `act` and `pr` are smooth (`act` being `pr` composed with the
  shearing automorphism `(t, w) ↦ (t, t w)`).
* The ground field `k` is algebraically closed of characteristic zero: the `G`-stability of the
  monomial saturation `ℳ(L)` (`comap_smul_monomialSaturation_eq_comap_snd`) is proved under these
  hypotheses.
* That `(B, D_B)` is an SNC base and that `L` is coherent are not hypotheses: they are not used.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

private theorem le_monomialSaturation' {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW : W.IdealSheafData} (I : W.IdealSheafData) :
    I ≤ monomialSaturation sB f DW I :=
  le_sInf fun J hJ V g hg => hJ V [] (fun _ h => by cases h) g hg

/-- **The clean part of a stable balanced ideal is stable.** Over an algebraically closed field `k`
of characteristic zero, let a smooth group `k`-scheme `G` act on the log smooth `B`-scheme
`(W, D_W, f)`, with action `act` and projection `pr : G × W ⟶ W`. If `L` is a balanced ideal sheaf
on `W` with `act* L · 𝒪 = pr* L · 𝒪`, then its clean part `L^cln` satisfies
`act* L^cln · 𝒪 = pr* L^cln · 𝒪`. -/
@[mmp "lem_tzn1_al_clean_part_stable"]
public theorem comap_smul_cleanPart_eq_comap_snd {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (G : Over (Spec (.of k))) [GrpObj G] [Smooth G.hom]
    [ModObj G (Over.mk (f ≫ sB))] (hact : IsLogAction G sB f DW) {L : W.IdealSheafData}
    (hL : IsBalanced sB DB f DW L)
    (hLst : L.comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      L.comap (snd G (Over.mk (f ≫ sB))).left) :
    (cleanPart sB f DW L).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      (cleanPart sB f DW L).comap (snd G (Over.mk (f ≫ sB))).left := by
  obtain ⟨hclean, -, hinv⟩ := hL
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
  have hM := comap_smul_monomialSaturation_eq_comap_snd hW G hact hclean hLst
  have hmul := Resolution.Internal.TupleRestrictionLift.mul_idealColon_eq
    (monomialSaturation sB f DW L) L hinv (le_monomialSaturation' L)
  have hNc := Stacks.Divisors.isPullbackDefined_of_flat
    (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left _ hinv
  have key : ∀ {X : Scheme.{u}} (g : X ⟶ W), (monomialSaturation sB f DW L).comap g *
      (cleanPart sB f DW L).comap g = L.comap g := fun g => by
    rw [← Stacks.IdealSheaf.comap_mul]
    exact congrArg (fun J => J.comap g) hmul
  have e3 : (monomialSaturation sB f DW L).comap
      (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left *
      (cleanPart sB f DW L).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left =
      (monomialSaturation sB f DW L).comap
      (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left *
      (cleanPart sB f DW L).comap (snd G (Over.mk (f ≫ sB))).left := by
    rw [key, hLst, ← key, hM]
  calc (cleanPart sB f DW L).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left
      = Resolution.idealColon ((monomialSaturation sB f DW L).comap
        (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left *
        (cleanPart sB f DW L).comap (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left)
        ((monomialSaturation sB f DW L).comap
        (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left) :=
        (Resolution.Internal.TupleRestrictionLift.idealColon_mul_cancel _ _ hNc).symm
    _ = _ := by
        rw [e3]
        exact Resolution.Internal.TupleRestrictionLift.idealColon_mul_cancel _ _ hNc

end MMP
