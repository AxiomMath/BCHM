module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.AssociatedPointsMono.Basic
public import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelian

/-!
# Injectivity of a map of quasi-coherent modules is tested at associated points

Let `X` be a locally Noetherian scheme and `u : F ⟶ G` a morphism of quasi-coherent
`𝒪_X`-modules. If the stalk map `u_x : F_x → G_x` is injective at every associated point `x`
of `F`, then `u` is injective, i.e. a monomorphism of `𝒪_X`-modules.

## Main results

* `mono_of_forall_isAssociatedPoint_injective_stalk`: a morphism of quasi-coherent modules on a
  locally Noetherian scheme which is injective on stalks at the associated points of its source
  is a monomorphism.

## Implementation notes

Associated points are `Stacks.Divisors.IsAssociatedPoint`. The stalk map at `x` is the map
of stalks of the underlying sheaves of abelian groups. Injectivity of `u` is `Mono u` in
`X.Modules`.

## References

* [The Stacks Project, Tag 0AVL](https://stacks.math.columbia.edu/tag/0AVL)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- **Injectivity is tested at associated points**. Let `X` be a locally Noetherian scheme and
`u : F ⟶ G` a morphism of quasi-coherent `𝒪_X`-modules whose stalk map `u_x` is injective at
every associated point `x` of `F`. Then `u` is a monomorphism. -/
@[mmp "lem_nud_stacks_mono_associated_points"]
public theorem mono_of_forall_isAssociatedPoint_injective_stalk {X : Scheme}
    [IsLocallyNoetherian X] {F G : X.Modules} [SheafOfModules.IsQuasicoherent F]
    [SheafOfModules.IsQuasicoherent G] (u : F ⟶ G)
    (hu : ∀ x : X, Stacks.Divisors.IsAssociatedPoint F x →
      Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map u.val)).hom) :
    Mono u :=
  Stacks.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints u
    fun x => (em (Stacks.Divisors.IsAssociatedPoint F x)).imp (hu x) id

end MMP.Mori
