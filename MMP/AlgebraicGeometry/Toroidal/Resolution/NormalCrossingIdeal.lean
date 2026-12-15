module
public import MMP.AlgebraicGeometry.Resolution.MaximalContact.Derivative

/-!
# The normal crossing ideal of a divisor

Let `Y` be a smooth variety of dimension `d ≥ 1` over a field `k` and `D` a reduced divisor on
`Y`. Let `I_D ⊆ 𝒪_Y` be the ideal sheaf of the reduced closed subscheme `Supp D`, and for `j : ℕ`
let `D^j(I_D)` be its `j`-th higher derivative ideal over `k`. The *normal crossing ideal* of `D`
is the product `𝒥_D = ∏_{j=1}^{d} D^j(I_D) ⊆ 𝒪_Y`.

## Main definitions

* `DivisorWithCoeffs.normalCrossingIdeal`: the ideal sheaf `𝒥_D = ∏_{j=1}^{d} D^j(I_D)`.

## Implementation notes

* The dimension `d` is an explicit argument, so `𝒥_D` is defined for every scheme `Y` over `k`
  and every `d : ℕ`; for `Y` smooth of dimension `d` this is the normal crossing ideal of `D`.
  Neither smoothness of `Y` nor `d ≥ 1` is assumed.
* `I_D` depends only on `Supp D`, so `D` may have coefficients in any type with a zero and need not
  be reduced.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Kollár, *Lectures on resolution of singularities*, 3.73]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorWithCoeffs

/-- The *normal crossing ideal* `𝒥_D = ∏_{j=1}^{d} D^j(I_D)` of a divisor `D` on a `k`-scheme `Y`,
where `I_D` is the ideal sheaf of the reduced closed subscheme `Supp D` and `D^j` is the `j`-th
higher derivative ideal over `k`. For `Y` smooth over `k` one takes `d = dim Y`. -/
@[expose, mmp "def_tsr_res2_snc_ideal"]
public noncomputable def normalCrossingIdeal {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) {R : Type*} [Zero R] (D : DivisorWithCoeffs R Y) (d : ℕ) :
    Y.IdealSheafData :=
  ∏ j ∈ Finset.Icc 1 d, MMP.Resolution.higherDerivativeIdeal sY D.suppIdeal j

end MMP.Mori.DivisorWithCoeffs
