module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ControlledTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs

/-!
# The transform of an ideal along a cobordant sequence

Let `W_n → ⋯ → W_0 = W` be a cobordant sequence (`CobordantSequence`) with blow-ups
`σ_{i+1} : W_{i+1} → W_i` and exceptional coordinates `s_{i+1}`, let `ℐ ⊆ 𝒪_W` be an ideal sheaf
and `a ≥ 0`. The running ideals are `ℐ_0 = ℐ` and `ℐ_{i+1} = σ_{i+1}^c(ℐ_i, a)`
(`cobordantControlledTransform`). When the sequence is `a`-admissible for `ℐ`
(`CobordantSequence.IsAdmissible`), the last of them, `ℐ_n ⊆ 𝒪_{W_n}`, is the *transform* of
`(ℐ, a)`.

## Main definitions

* `CobordantSequence.transform S ℐ a`: the ideal `ℐ_n ⊆ 𝒪_{W_n}` obtained from `ℐ` by the
  successive controlled transforms `σ_{i+1}^c(-, a)` along the cobordant sequence `S`.

## Implementation notes

* The transform is defined by recursion on the cobordant sequence for every `S`, without assuming
  that `S` is `a`-admissible for `ℐ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The *transform* of `(ℐ, a)` along the cobordant sequence `S` on `W` ending at `W_n = X`: the
ideal `ℐ_n ⊆ 𝒪_X`, where `ℐ_0 = ℐ` and `ℐ_{i+1} = σ_{i+1}^c(ℐ_i, a)` is the controlled transform
along the `(i+1)`-st blow-up of `S`. -/
@[mmp "def_tzn1_cb_sequence_transform"]
public noncomputable def CobordantSequence.transform {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} :
    CobordantSequence sB DB f DW n X fX DX act s → W.IdealSheafData → ℕ → X.IdealSheafData
  | .nil _, ℐ, _ => ℐ
  | .snoc S _ _ _ _ _ σ t _ _ _ _ _ _, ℐ, a =>
      cobordantControlledTransform σ t (S.transform ℐ a) a

end MMP

end
