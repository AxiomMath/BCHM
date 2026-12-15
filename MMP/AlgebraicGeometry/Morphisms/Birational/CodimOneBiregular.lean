module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.BiregularLocusCodimOnePoints

/-!
# Codimension-one points lie in the biregular locus

Let `f : Y ⟶ X` be a proper birational morphism of varieties over a field `k` with `X` normal,
and let `V_f` be the union of the opens of `X` over which `f` is an isomorphism. Every point of
`X` of codimension one, i.e. with `dim 𝒪_{X,x} = 1`, lies in `V_f`. Equivalently, the closed
complement of `V_f` has codimension at least two in `X`.

## Main results

* `Mori.mem_biregularLocus_of_ringKrullDim_stalk_eq_one`: a point `x` of `X` with
  `dim 𝒪_{X,x} = 1` lies in `biregularLocus f`.

## Implementation notes

In [KollarMori1998] the base field is `ℂ` and both `X` and `Y` are normal. The theorem
`Mori.mem_biregularLocus_of_ringKrullDim_stalk_eq_one` holds over an arbitrary field `k` and
requires only `X` to be normal, with `Y` a variety. The codimension of a point `x` is the Krull
dimension of its local ring `𝒪_{X,x}`.

## References

* [J. Kollár and S. Mori, *Birational geometry of algebraic varieties*][KollarMori1998],
  Notation 0.4 and 2.62–2.63.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Codimension-one points lie in the biregular locus.** Let `f : Y ⟶ X` be a proper
birational morphism of `k`-varieties with `X` normal. Every point `x` of `X` of codimension one
lies in `biregularLocus f`, the union of the opens of `X` over which `f` is an isomorphism. -/
@[mmp "lem_bpr_codim_one_biregular"]
public theorem mem_biregularLocus_of_ringKrullDim_stalk_eq_one {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) (f : Y ⟶ X)
    (hY : MMP.Mori.IsVariety k (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f) {x : X}
    (hx : ringKrullDim (X.presheaf.stalk x) = 1) :
    x ∈ biregularLocus f := by
  exact mem_biregularLocus_of_ringKrullDim_stalk_le_one hX f hY hf hx.le

end MMP.Mori
