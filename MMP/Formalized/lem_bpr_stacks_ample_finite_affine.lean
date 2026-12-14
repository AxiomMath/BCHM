module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAffineNonvanishing.Basic

/-!
# Affine nonvanishing loci of an ample sheaf through a finite set of points

Let `X` be a scheme and `L` an ample invertible `𝒪_X`-module. For every finite set `E` of points
of `X` contained in an open subset `W`, there are an integer `n ≥ 1` and a global section `s` of
`L^{⊗ n}` whose nonvanishing locus `X_s` is affine and satisfies `E ⊆ X_s ⊆ W`.

## Main results

* `exists_isAffineOpen_powNonvanishingOpen_of_isAmple`: there are `n ≥ 1` and a global section `s`
  of `L^{⊗ n}` with `X_s` affine and `E ⊆ X_s ⊆ W`.

## Implementation notes

Ampleness is `Stacks.Ample.IsAmple`: `X` is quasi-compact and every point has an affine
nonvanishing locus of a section of some positive tensor power of `L`. The tensor power `L^{⊗ n}`
is `Stacks.Ample.tensorPowModule X L n`, and the nonvanishing locus `X_s` of a global section `s`
of it is `Stacks.AmpleTheory.powNonvanishingOpen X L n s`.

## References

* [Stacks, Tags 09NV and 01ZY]
-/

universe u

open AlgebraicGeometry

namespace MMP

/-- **Ample sheaves and finite sets of points.** If `L` is an ample invertible sheaf on `X`, `W`
is open and `E ⊆ W` is finite, then for some `n ≥ 1` there is a global section `s` of `L^{⊗ n}`
whose nonvanishing locus `X_s` is affine with `E ⊆ X_s ⊆ W`. -/
@[mmp "lem_bpr_stacks_ample_finite_affine"]
public theorem exists_isAffineOpen_powNonvanishingOpen_of_isAmple {X : Scheme.{u}}
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
    {E : Set X} (hE : E.Finite) (W : X.Opens) (hEW : E ⊆ W) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(Stacks.Ample.tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (Stacks.AmpleTheory.powNonvanishingOpen X L n s) ∧
        E ⊆ Stacks.AmpleTheory.powNonvanishingOpen X L n s ∧
        (Stacks.AmpleTheory.powNonvanishingOpen X L n s : Set X) ⊆ W :=
  Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite L hL hE W
    hEW

end MMP
