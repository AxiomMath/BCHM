module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.Defs

/-!
# The log stratum germ at a point

Let `(W, D_W, f)` be a log smooth `B`-scheme, `w ∈ W` a closed point, `𝒪^h_{W,w}` the
henselization of `𝒪_{W,w}`, and `𝔭_1, …, 𝔭_k` the branches of `D_W` at `w`
(`IdealSheafData.branches`). The *log stratum germ* at `w` is the local scheme
`C_w = Spec 𝒪^h_{W,w} ⧸ (𝔭_1 + ⋯ + 𝔭_k)`. Its maximal ideal `𝔪_{C_w}` is the image of the maximal
ideal of `𝒪^h_{W,w}`, i.e. `IsLocalRing.maximalIdeal` of the quotient ring.

## Main definitions

* `IdealSheafData.logStratumGerm D w Rh`: the spectrum of `Rh ⧸ ⨆ 𝔭`, where `𝔭` runs over
  the branches of `D` at `w` seen in the `𝒪_{W,w}`-algebra `Rh`.

## Implementation notes

* As for `IdealSheafData.branches`, the henselization enters as an `𝒪_{W,w}`-algebra `Rh`;
  that `Rh` is a henselization of `𝒪_{W,w}`, that `(W, D, f)` is log smooth and that `w` is
  closed are hypotheses of the results about `C_w`, not of the definition.
* The sum `𝔭_1 + ⋯ + 𝔭_k` of the (finitely many) branches is the supremum `sSup` of the set of
  branches in the lattice of ideals of `Rh`. When there are no branches (`w ∉ D`) this is `⊥`
  and `C_w = Spec 𝒪^h_{W,w}`.
* The definition is an `abbrev`, so the coordinate ring `Rh ⧸ sSup (branches D w Rh)`, its
  maximal ideal and its cotangent space are available directly.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open AlgebraicGeometry

universe u v

namespace MMP.IdealSheafData

/-- The *log stratum germ* of a closed subscheme `D ⊆ W` at a point `w`, seen in an
`𝒪_{W,w}`-algebra `Rh`: the scheme `Spec Rh ⧸ (𝔭_1 + ⋯ + 𝔭_k)`, where `𝔭_1, …, 𝔭_k` are the
branches of `D` at `w` (`IdealSheafData.branches`). When `Rh` is a henselization of
`𝒪_{W,w}` this is the local scheme `C_w` of the log smooth scheme `(W, D)` at `w`. -/
@[mmp "def_tzn1_qt_log_stratum_germ"]
public noncomputable abbrev logStratumGerm {W : Scheme.{u}} (D : W.IdealSheafData) (w : W)
    (Rh : Type v) [CommRing Rh] [Algebra (W.presheaf.stalk w) Rh] : Scheme.{v} :=
  Spec (CommRingCat.of (Rh ⧸ sSup (branches D w Rh)))

end MMP.IdealSheafData
