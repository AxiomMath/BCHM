module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SemiampleSections

/-!
# Coherence of higher direct images under proper morphisms

Let `f : X ⟶ Y` be a proper morphism of schemes with `Y` locally Noetherian, and let `𝓕` be a
coherent `𝒪_X`-module. Then every higher direct image `R^i f_* 𝓕` is a coherent `𝒪_Y`-module
(Grothendieck's coherence theorem).

## Main results

* `isCoherent_rightDerived_pushforward_of_isProper`: `R^i f_* 𝓕` is coherent for every `i : ℕ`.

## Implementation notes

The higher direct image `R^i f_*` is Mathlib's right derived functor
`(Scheme.Modules.pushforward f).rightDerived i`, computed by injective resolutions. The theorem is
usually stated for Noetherian `X` and `Y`; local Noetherianity of `Y` suffices, since `X` is then
locally Noetherian, being of finite type over `Y`.

## References

* [The Stacks project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **Grothendieck's coherence theorem.** For a proper morphism `f : X ⟶ Y` with `Y` locally
Noetherian and a coherent `𝒪_X`-module `𝓕`, every higher direct image `R^i f_* 𝓕` is coherent. -/
@[mmp "lem_wpos_stacks_proper_coherent"]
public theorem isCoherent_rightDerived_pushforward_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [IsLocallyNoetherian Y] (F : X.Modules) [F.IsCoherent] (i : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerived i).obj F).IsCoherent := by
  let : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  have := isWeakSerreClass_coherentModules Y
  exact ObjectProperty.prop_of_iso (P := fun P : Y.Modules => P.IsCoherent)
    ((Stacks.DerivedIndexing.rightDerivedIso.{u, u, u + 1, u + 1, u + 1, u + 1}
      (Scheme.Modules.pushforward f) i).app F).symm
    (ProperCoherenceWitness.higherDirectImageIsCoherent X Y f inferInstance inferInstance F
      inferInstance i)

end MMP
