module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Admissible
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ControlledTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Defs

/-!
# Admissible sequences for a marked ideal

Let `(ℐ, a)` be a marked ideal on the log smooth `B`-scheme `W` (`MarkedIdeal`). A cobordant
sequence `W_n → ⋯ → W_0 = W` (`CobordantSequence`), with centres `J^{(k)} = K_k^{1/d_k}` on `W_k`
and ideals of sections `J^{(k)}_e` (`weightedSectionIdeal`), is *`(ℐ, a)`-admissible* if it is
`a`-admissible for `ℐ` (`CobordantSequence.IsAdmissible`): setting `ℐ_0 = ℐ` and
`ℐ_{k+1} = s_{k+1}^{-a} ℐ_k 𝒪_{W_{k+1}}` (`cobordantControlledTransform`), one has
`ℐ_k ⊆ J^{(k)}_a` for every `k < n`. Since `J^{(k)}_0 = 𝒪_{W_k}`, every cobordant sequence is
`(ℐ, 0)`-admissible.

## Main definitions

* `MarkedIdeal.IsAdmissible 𝔞 S`: the cobordant sequence `S` on `W` is `𝔞`-admissible, for the
  marked ideal `𝔞 = (ℐ, a)` on `W`.

## Implementation notes

* Admissibility of a sequence for `ℐ` with marking `a` is the inductive predicate
  `CobordantSequence.IsAdmissible S ℐ a ℐ'`, whose last index `ℐ'` is the running ideal `ℐ_n`
  on the last scheme `W_n`. The sequence is admissible exactly when this holds for some `ℐ'`, so
  `𝔞`-admissibility is the existence of such a running ideal.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.1
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- The cobordant sequence `S` on `W` is *`(ℐ, a)`-admissible* for the marked ideal
`𝔞 = (ℐ, a)` on `W`: it is `a`-admissible for `ℐ`, i.e. with `ℐ_0 = ℐ` and
`ℐ_{k+1} = σ_{k+1}^c(ℐ_k, a)` the controlled transforms, each centre `J^{(k)}` of `S` satisfies
`ℐ_k ⊆ J^{(k)}_a`. -/
@[mmp "def_tzn1_mk_marked_admissible"]
public def IsAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}
    (𝔞 : MarkedIdeal W) (S : CobordantSequence sB DB f DW n X fX DX act s) : Prop :=
  ∃ ℐ' : X.IdealSheafData, S.IsAdmissible 𝔞.I 𝔞.m ℐ'

end MarkedIdeal

end MMP

end
