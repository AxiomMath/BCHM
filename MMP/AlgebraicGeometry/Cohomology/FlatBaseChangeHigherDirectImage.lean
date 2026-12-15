module

public import MMP.Attr
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom
public import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiSliceComponentModule

/-!
# Flat base change for higher direct images

Let `p : Z ⟶ T` be a quasi-compact quasi-separated morphism of schemes, `u : T' ⟶ T` a flat
morphism, and `Z' = Z ×_T T'` with projections `p' : Z' ⟶ T'` and `u' : Z' ⟶ Z`. For every
quasi-coherent `𝒪_Z`-module `𝓕` and every degree `j`, the base change map
`u^* R^j p_* 𝓕 ⟶ R^j p'_* u'^* 𝓕` is an isomorphism.

## Main results

* `isIso_higherBaseChangeMap_of_flat`: flat base change for the higher direct images of a
  quasi-coherent module along a quasi-compact quasi-separated morphism.

## Implementation notes

The fibre square is an arbitrary pullback square `IsPullback u' p' p u`, not the chosen fibre
product. The higher direct image `R^j p_*` is the right derived functor `rightDerivedPlus j` of the
pushforward of sheaves of modules, indexed by `j : ℤ` (it vanishes in negative degrees), and the
base change map is `Stacks.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeMap`: the
`j`-th cohomology of the derived base change transformation `u^* R p_* ⟶ R p'_* u'^*`, read
through the identification of `H^j (u^* -)` with `u^* H^j` that holds because `u^*` is exact for
flat `u`.

The result holds for any quasi-compact quasi-separated morphism `p`, with no Noetherian or
separatedness hypothesis; these are the hypotheses of [Stacks, Tag 02KH].

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

open AlgebraicGeometry CategoryTheory

namespace MMP

/-- **Flat base change** ([Stacks, Tag 02KH]). Let `p : Z ⟶ T` be quasi-compact and
quasi-separated, `u : T' ⟶ T` flat, and `Z'` a pullback of `p` along `u`, given by
`H : IsPullback u' p' p u`, with projections `p' : Z' ⟶ T'` and `u' : Z' ⟶ Z`. For a
quasi-coherent `𝒪_Z`-module `𝓕`, the base change map `u^* R^j p_* 𝓕 ⟶ R^j p'_* u'^* 𝓕` is an
isomorphism in every degree `j`. -/
@[mmp "lem_wpos_stacks_flat_base_change"]
public theorem isIso_higherBaseChangeMap_of_flat {Z Z' T T' : Scheme} {p : Z ⟶ T}
    {p' : Z' ⟶ T'} {u : T' ⟶ T} {u' : Z' ⟶ Z} (H : IsPullback u' p' p u) [Flat u]
    [QuasiCompact p] [QuasiSeparated p] (𝓕 : Z.Modules) [𝓕.IsQuasicoherent] (j : ℤ) :
    IsIso (Stacks.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeMap H 𝓕 j) :=
  Stacks.AlgebraicGeometry.FlatBaseChangeDerived.isIso_higherBaseChangeMap H 𝓕 j

end MMP
