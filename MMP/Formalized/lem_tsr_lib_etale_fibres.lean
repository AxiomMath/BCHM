module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Etale.OverField

/-!
# Fibres of étale morphisms

Let `g : W ⟶ X` be an étale morphism of schemes and `x ∈ X`. The fibre
`W ×_X Spec κ(x)` is étale over the field `κ(x)`, so it is covered by spectra of étale
`κ(x)`-algebras, i.e. of finite products of finite separable field extensions of `κ(x)`. Hence
the fibre is a discrete scheme, and it is the disjoint union of the spectra of finite separable
field extensions of `κ(x)`, compatibly with the projection to `Spec κ(x)`.

## Main results

* `exists_fiber_iso_sigma_spec`: the fibre `g.fiber x` is isomorphic over `Spec κ(x)` to a
  coproduct `∐ i, Spec K i` of spectra of finite separable field extensions `K i` of `κ(x)`.

## Implementation notes

The fibre is `AlgebraicGeometry.Scheme.Hom.fiber`, the pullback of `g` along
`Spec κ(x) ⟶ X`, with structure morphism `Scheme.Hom.fiberToSpecResidueField`. The disjoint
union is the categorical coproduct in `Scheme`; the index type is arbitrary since `W` need not
be quasi-compact. The isomorphism is required to commute with the maps to `Spec κ(x)`, so that
each `K i` is an extension of `κ(x)` through the fibre's structure morphism.

## References

* [The Stacks Project, Tag 02GL][stacks-project]
* [The Stacks Project, Tag 00U3][stacks-project]
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace MMP.Etale

/-- **Fibres of étale morphisms.** If `g : W ⟶ X` is étale and `x : X`, then the fibre
`W ×_X Spec κ(x)` is, over `Spec κ(x)`, a disjoint union of spectra of finite separable field
extensions of `κ(x)`. -/
@[mmp "lem_tsr_lib_etale_fibres"]
public theorem exists_fiber_iso_sigma_spec {W X : Scheme.{u}} (g : W ⟶ X) [Etale g] (x : X) :
    ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra (X.residueField x) (K i)),
      (∀ i, Module.Finite (X.residueField x) (K i) ∧
        Algebra.IsSeparable (X.residueField x) (K i)) ∧
      ∃ e : g.fiber x ≅ ∐ fun i ↦ Spec (.of (K i)),
        e.hom ≫ Sigma.desc (fun i ↦
          Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (K i)))) =
          g.fiberToSpecResidueField x :=
  exists_iso_sigma_spec_of_etale (k := X.residueField x) (g.fiberToSpecResidueField x)

end MMP.Etale
