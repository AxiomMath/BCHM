module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support

/-!
# Order reductions of marked ideals

We define when a cobordant sequence is an order reduction of a marked ideal.

Fix a field `k`, a scheme `B` over `k` with boundary `D_B`, and a log smooth scheme `W` over `B`
with structure morphism `f : W → B` and boundary `D_W`. Let `𝔞 = (ℐ, a)` be a marked ideal on
`W` (`MarkedIdeal`), consisting of an ideal sheaf `ℐ` and a natural number `a`, and let
`S : W_n → ⋯ → W_0 = W` be a cobordant sequence (`CobordantSequence`), whose last scheme `W_n`
carries a structure morphism `W_n → B` and a boundary `D_{W_n}`. Then `S` is an *order reduction*
of `𝔞` if it is `𝔞`-admissible (`MarkedIdeal.IsAdmissible`) and the transform `S^c(ℐ, a)` of `𝔞`
along `S` (`MarkedIdeal.transform`), a marked ideal on `W_n`, has empty support
(`MarkedIdeal.logSupport`) with respect to `W_n → B` and `D_{W_n}`.

## Main definitions

* `MarkedIdeal.IsOrderReduction 𝔞 S`: the cobordant sequence `S` on `W` is an order reduction of
  the marked ideal `𝔞` on `W`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.1
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.6
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- The cobordant sequence `S : W_n → ⋯ → W_0 = W` is an *order reduction* of the marked ideal
`𝔞 = (ℐ, a)` on `W`: it is `𝔞`-admissible and the transform `S^c(ℐ, a)` on `W_n` has empty
support. -/
@[mmp "def_tzn1_mk_order_reduction"]
public def IsOrderReduction {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}
    (𝔞 : MarkedIdeal W) (S : CobordantSequence sB DB f DW n X fX DX act s) : Prop :=
  𝔞.IsAdmissible S ∧ (𝔞.transform S).logSupport fX DX = ∅

end MarkedIdeal

end MMP

end
