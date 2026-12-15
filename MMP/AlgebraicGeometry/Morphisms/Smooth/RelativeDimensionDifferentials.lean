module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic

/-!
# Smooth morphisms of relative dimension `d` and their differentials

A morphism of schemes `h : Y ⟶ X` is smooth of relative dimension `d` (Mathlib's
`SmoothOfRelativeDimension d h`: locally on `Y` and `X` it is given by standard smooth algebras of
relative dimension `d`) if and only if it is smooth and its sheaf of relative differentials
`Ω_{Y/X}` is finite locally free of rank `d`. In particular `h` is étale if and only if it is
smooth with `Ω_{Y/X} = 0`. Smoothness with `Ω` locally free of rank `d` is stable under base
change, and under composition the ranks add.

## Main results

* `smoothOfRelativeDimension_iff_smooth_and_isFiniteLocallyFreeOfRank`: the characterisation of
  smoothness of relative dimension `d`, of étale morphisms, and the stability under base change and
  composition, as one conjunction.

## Implementation notes

The statement holds for an arbitrary morphism of schemes, with no finite-type hypothesis and no
base field. The converse of the first clause compares, at every point `y`, the rank of the free
stalk `Ω_{Y/X,y}` with the dimension of the fibre through `y`; for a smooth morphism the two agree.

## References

* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
* [Stacks Project, Tag 02K4](https://stacks.math.columbia.edu/tag/02K4)
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace MMP

/-- **Smooth morphisms of relative dimension `d`.** For a morphism of schemes `h : Y ⟶ X`:
1. `h` is smooth of relative dimension `d` iff it is smooth and `Ω_{Y/X}` is finite locally free
   of rank `d`;
2. `h` is étale iff it is smooth and `Ω_{Y/X} = 0`;
3. if `h` is smooth with `Ω_{Y/X}` locally free of rank `d`, so is every base change
   `Y ×_X X' ⟶ X'`;
4. if moreover `u : Y' ⟶ Y` is smooth with `Ω_{Y'/Y}` locally free of rank `e`, then `u ≫ h` is
   smooth with `Ω_{Y'/X}` locally free of rank `d + e`. -/
@[mmp "lem_tsr_lib_smooth_relative_dimension"]
public theorem smoothOfRelativeDimension_iff_smooth_and_isFiniteLocallyFreeOfRank
    {X Y : Scheme.{u}} (h : Y ⟶ X) (d : ℕ) :
    (SmoothOfRelativeDimension d h ↔
      Smooth h ∧ SheafOfModules.IsFiniteLocallyFreeOfRank (Scheme.Hom.relativeDifferentials h) d) ∧
    (Etale h ↔ Smooth h ∧ IsZero (Scheme.Hom.relativeDifferentials h)) ∧
    (Smooth h → SheafOfModules.IsFiniteLocallyFreeOfRank (Scheme.Hom.relativeDifferentials h) d →
      ∀ {X' : Scheme.{u}} (g : X' ⟶ X), Smooth (pullback.snd h g) ∧
        SheafOfModules.IsFiniteLocallyFreeOfRank
          (Scheme.Hom.relativeDifferentials (pullback.snd h g)) d) ∧
    (Smooth h → SheafOfModules.IsFiniteLocallyFreeOfRank (Scheme.Hom.relativeDifferentials h) d →
      ∀ {Y' : Scheme.{u}} (u : Y' ⟶ Y) (e : ℕ), Smooth u →
        SheafOfModules.IsFiniteLocallyFreeOfRank (Scheme.Hom.relativeDifferentials u) e →
        Smooth (u ≫ h) ∧
          SheafOfModules.IsFiniteLocallyFreeOfRank
            (Scheme.Hom.relativeDifferentials (u ≫ h)) (d + e)) := by
  have key : ∀ {X Y : Scheme.{u}} (h : Y ⟶ X) (d : ℕ), SmoothOfRelativeDimension d h ↔
      Smooth h ∧ SheafOfModules.IsFiniteLocallyFreeOfRank
        (Scheme.Hom.relativeDifferentials h) d := by
    intro X Y h d
    constructor
    · intro hd
      exact ⟨SmoothOfRelativeDimension.smooth d h,
        Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials h d⟩
    · rintro ⟨hs, hr⟩
      refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq h d fun y => ?_
      rw [← finrank_stalk_relativeDifferentials_eq_fiberDimensionAt h y]
      have hfl := Scheme.Hom.isFiniteLocallyFree_relativeDifferentials h
      have htf : SheafOfModules.IsFinitePresentation (Scheme.Hom.relativeDifferentials h) ∧
          ∀ x : Y, Module.Free (Y.presheaf.stalk x)
            ((Scheme.Hom.relativeDifferentials h).presheaf.stalk x) :=
        ((Scheme.Modules.flat_finitePresentation_locallyFree_fiberRank_tfae
          (Scheme.Hom.relativeDifferentials h)).out 4 2).mp hfl
      have hfree := htf.2 y
      have h1 := Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank
        (Scheme.Hom.relativeDifferentials h) d y
      rw [Scheme.Modules.fiberRank_eq_finrank_stalk _ y hfree] at h1
      exact_mod_cast h1
  refine ⟨key h d, ?_, ?_, ?_⟩
  · constructor
    · intro he
      exact ⟨inferInstance, Scheme.Hom.isZero_relativeDifferentials_of_formallyUnramified h⟩
    · rintro ⟨hs, hz⟩
      have : FormallyUnramified h :=
        (Scheme.Hom.formallyUnramified_iff_isZero_relativeDifferentials h).mpr hz
      exact Etale.of_formallyUnramified_of_flat h
  · intro hs hr X' g
    have := (key h d).mpr ⟨hs, hr⟩
    exact (key (pullback.snd h g) d).mp inferInstance
  · intro hs hr Y' u e hu hru
    have := (key h d).mpr ⟨hs, hr⟩
    have := (key u e).mpr ⟨hu, hru⟩
    rw [Nat.add_comm]
    exact (key (u ≫ h) (e + d)).mp inferInstance

end MMP
