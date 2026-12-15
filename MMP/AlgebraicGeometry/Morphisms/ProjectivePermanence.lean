module

public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition

/-!
# Permanence properties of projective morphisms

Let `S` be a scheme. For a quasi-coherent `𝒪_S`-module `ℰ` of finite type, write `ℙ_S(ℰ) ⟶ S` for
its projective bundle. A morphism of schemes `p : X ⟶ S` is projective, written
`IsGrothendieckProjective p`, when for some such `ℰ` it factors as a closed immersion `X ⟶ ℙ_S(ℰ)`
followed by the projection `ℙ_S(ℰ) ⟶ S`. Projective morphisms satisfy five permanence properties:

* finite morphisms are projective;
* projective morphisms are proper, in particular separated;
* projectivity is stable under base change;
* for morphisms `f : X ⟶ Y` and `g : Y ⟶ S`, the composite `f ≫ g` is projective when `f` and `g`
  are projective and `S` is quasi-compact and quasi-separated;
* for morphisms `f : X ⟶ Y` and `g : Y ⟶ S`, if `f ≫ g` is projective and `g` is separated, then
  `f` is projective.

## Main results

* `isGrothendieckProjective_permanence`: finite morphisms are projective, projective morphisms are
  proper and separated, projectivity is stable under base change and under composition over a
  quasi-compact quasi-separated base, and for `f : X ⟶ Y` and `g : Y ⟶ S` the morphism `f` is
  projective whenever `f ≫ g` is projective and `g` is separated.

## Implementation notes

The composition property is stated for a quasi-compact and quasi-separated base `S` rather than
for a variety; every variety is quasi-compact and quasi-separated. Base change is stated for
morphisms `f : X ⟶ S` and `g : Y ⟶ S` with `g` projective, and asserts that the first projection
`pullback.fst f g : X ×_S Y ⟶ X`, the base change of `g` along `f`, is projective; projectivity of
the second projection `pullback.snd f g` follows by exchanging `f` and `g`.

## References

* [Stacks Project, Tag 01W7](https://stacks.math.columbia.edu/tag/01W7)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
* [Stacks Project, Tag 0B3I](https://stacks.math.columbia.edu/tag/0B3I)
* [Stacks Project, Tag 0C4P](https://stacks.math.columbia.edu/tag/0C4P)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace MMP

/-- **Permanence properties of projective morphisms.** Finite morphisms are projective;
projective morphisms are proper and separated; base changes of projective morphisms are
projective; a composite of projective morphisms over a quasi-compact quasi-separated base is
projective; and for morphisms `f : X ⟶ Y` and `g : Y ⟶ S`, if `f ≫ g` is projective and `g` is
separated, then `f` is projective. -/
@[mmp "lem_tsr_lib_projective_operations"]
public theorem isGrothendieckProjective_permanence :
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsFinite f → IsGrothendieckProjective f) ∧
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsGrothendieckProjective f →
      IsProper f ∧ IsSeparated f) ∧
    (∀ {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S), IsGrothendieckProjective g →
      IsGrothendieckProjective (pullback.fst f g)) ∧
    (∀ {X Y S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ Y) (g : Y ⟶ S),
      IsGrothendieckProjective f → IsGrothendieckProjective g →
        IsGrothendieckProjective (f ≫ g)) ∧
    (∀ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S), IsSeparated g →
      IsGrothendieckProjective (f ≫ g) → IsGrothendieckProjective f) :=
  ⟨fun f _ => Stacks.FiniteMorphismProjective.isProjective_of_isFinite f,
    fun f h => have := h.isProper; ⟨this, inferInstance⟩,
    fun f g h => IsProjective.pullback_fst f h, fun f g hf hg => hf.comp hg,
    fun f g _ h => IsProjective.of_comp f g h⟩

end MMP

end
