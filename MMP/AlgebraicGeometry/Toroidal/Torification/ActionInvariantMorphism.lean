module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificBlowup
public import MMP.AlgebraicGeometry.Toroidal.Torification.ActionLift

/-!
# Invariance of a morphism under a torus action on a torific blow-up

Let `k` be a field, let a diagonalizable group `T = Spec k[M]` act on a `k`-scheme `X` by
`act_X : T × X → X`, and let `pr : T × X → X` be the second projection. Let `π : X → Y` be a
morphism, `l` a finite family of characters, and `b : X^tor → X` the normalized blow-up of `X`
along the torific ideal `𝓘_l = torificIdeal X π l`. If a morphism `f : X → B` is `T`-invariant,
that is `f ∘ act_X = f ∘ pr`, then for every action `act` of `T` on `X^tor` for which `b` is
equivariant, the composite `f ∘ b` is `T`-invariant: `f ∘ b ∘ act = f ∘ b ∘ pr` as morphisms
`T × X^tor → B`.

Equivariance of `b` says `b ∘ act = act_X ∘ (id_T × b)`, hence
`f ∘ b ∘ act = f ∘ pr ∘ (id_T × b) = f ∘ b ∘ pr`.

## Main results

* `normalizedBlowUp_torificIdeal_smul_comp`: if `f` is `T`-invariant, then so is `f ∘ b`, for every
  action of `T` on `X^tor` making `b` equivariant.

## Implementation notes

* Actions of `T` on `k`-schemes are `CategoryTheory.ModObj` structures for the monoid object
  `Spec k[M]` of `Over (Spec k)`, the product `T × X^tor` is the tensor product in
  `Over (Spec k)`, `act` is `CategoryTheory.ModObj.smul` and `pr` is
  `CategoryTheory.CartesianMonoidalCategory.snd`. The scheme `X^tor` is viewed over `Spec k`
  through `b`, and equivariance of `b` is `CategoryTheory.IsModHom`.
* Abramovich and Temkin state the invariance of `f ∘ b` for an action on a log smooth
  `B`-scheme `(X, D_X, f)` as in `IsLogAction`, with `π` a good quotient and `l` a torific family.
  Only the invariance `f ∘ act_X = f ∘ pr` (the field `IsLogAction.smul_comp`) is used, so it is
  the only hypothesis; the action on `X^tor` is an arbitrary one for which `b` is equivariant, such
  as the one provided by `IsGoodQuotient.existsUnique_torificBlowUp_action`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*][AbramovichTemkin2016], §4.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- **Invariance under an action on the torific blow-up.** Let `T = Spec k[M]` act on the
`k`-scheme `X`, let `b = normalizedBlowUp (torificIdeal X π l) hI : X^tor ⟶ X.left` be the
torific blow-up, and let `f : X.left ⟶ B` be `T`-invariant, `f ∘ act = f ∘ pr`. Then for every
action of `T` on `X^tor` (viewed over `Spec k` through `b`) for which `b` is equivariant,
`f ∘ b ∘ act = f ∘ b ∘ pr` as morphisms `T × X^tor ⟶ B`. -/
@[mmp "lem_tzn1_qt_torific_action_invariant"]
public theorem normalizedBlowUp_torificIdeal_smul_comp {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} (π : X.left ⟶ Y) {ι : Type*} [Fintype ι] (l : ι → M)
    (hI : ∀ U : (blowUp (torificIdeal X π l)).Opens,
      IsCompact (U : Set (blowUp (torificIdeal X π l))) → (irreducibleComponents U).Finite)
    {B : Scheme.{u}} (f : X.left ⟶ B)
    (hf : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ f =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ f)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk (normalizedBlowUp (torificIdeal X π l) hI) rfl :
        Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom) ⟶ X)] :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))).left ≫
        normalizedBlowUp (torificIdeal X π l) hI ≫ f =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))).left ≫
        normalizedBlowUp (torificIdeal X π l) hI ≫ f := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  set b' : Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom) ⟶ X :=
    Over.homMk (normalizedBlowUp (torificIdeal X π l) hI) rfl with hb'
  have h1 : ModObj.smul (M := G) (X := Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))
      ≫ b' = G ◁ b' ≫ ModObj.smul (M := G) (X := X) := IsModHom.smul_hom
  have h2 := congrArg Over.Hom.left h1
  rw [Over.comp_left, Over.comp_left] at h2
  have h3 : (G ◁ b' ≫ snd G X) = snd G _ ≫ b' := whiskerLeft_snd G b'
  have h4 := congrArg Over.Hom.left h3
  rw [Over.comp_left, Over.comp_left] at h4
  have h2' : (ModObj.smul (M := G)
      (X := Over.mk (normalizedBlowUp (torificIdeal X π l) hI ≫ X.hom))).left ≫
      normalizedBlowUp (torificIdeal X π l) hI =
      (G ◁ b').left ≫ (ModObj.smul (M := G) (X := X)).left := h2
  rw [← Category.assoc, h2', Category.assoc, hf, ← Category.assoc, h4]
  simp [hb']
  rfl

end MMP

end
