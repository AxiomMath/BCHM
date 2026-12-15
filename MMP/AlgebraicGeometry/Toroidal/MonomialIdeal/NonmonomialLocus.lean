module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Defs

/-!
# The non-monomial locus of an ideal sheaf

Let `(B, D_B)` be an SNC base over a field `k` and `(W, D_W, f)` a log smooth `B`-scheme
(`IsLogSmoothOver`). For an ideal sheaf `𝒦 ⊆ 𝒪_W`, the *non-monomial locus* `N(𝒦) ⊆ W` is the set
of points `w` such that for no open neighbourhood `O` of `w` is the restriction `𝒦|_O` a monomial
ideal (`IsMonomialIdeal`) on the open subscheme `(O, D_W ∩ O, f|_O)`. Its complement is the union
of the open sets on which `𝒦` is monomial.

## Main definitions

* `nonMonomialLocus`: the non-monomial locus `N(𝒦)` of an ideal sheaf `𝒦`.

## Implementation notes

* An open subscheme `O` of `W` carries the boundary `D_W.comap O.ι` and the structure morphism
  `O.ι ≫ f`, and the restriction of `𝒦` is `𝒦.comap O.ι`, the scheme-theoretic preimage along
  the open immersion `O.ι : O ⟶ W`.
* Abramovich, Temkin and Włodarczyk consider coherent ideals on a log smooth `B`-scheme. The
  definition is stated for any ideal sheaf `𝒦` and any triple `(W, D_W, f)`, assuming neither
  coherence of `𝒦` nor log smoothness of `(W, D_W, f)`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The *non-monomial locus* `N(𝒦)` of an ideal sheaf `𝒦` on `(W, D_W, f)` over `(B, D_B)`: the
points `w` such that for no open neighbourhood `O` of `w` is `𝒦|_O` a monomial ideal on the open
subscheme `(O, D_W ∩ O, f|_O)`. -/
@[expose, mmp "def_tzn1_or_nonmonomial_locus"]
public def nonMonomialLocus {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (K : W.IdealSheafData) : Set W :=
  {w | ∀ O : W.Opens, w ∈ O → ¬ IsMonomialIdeal sB DB (O.ι ≫ f) (DW.comap O.ι) (K.comap O.ι)}

/-- A point `w` lies in the non-monomial locus of `K` iff no open neighbourhood `O` of `w` has
`K|_O` monomial on `(O, D_W ∩ O, f|_O)`. -/
@[simp]
public theorem mem_nonMonomialLocus_iff {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW K : W.IdealSheafData}
    {w : W} :
    w ∈ nonMonomialLocus sB DB f DW K ↔
      ∀ O : W.Opens, w ∈ O → ¬ IsMonomialIdeal sB DB (O.ι ≫ f) (DW.comap O.ι) (K.comap O.ι) :=
  Iff.rfl

end MMP
