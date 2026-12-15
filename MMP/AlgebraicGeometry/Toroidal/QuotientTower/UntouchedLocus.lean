module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs

/-!
# The untouched locus of a cobordant sequence

Let `(W_n, T_n) → ⋯ → (W_0, T_0 = 1)` be a cobordant sequence (`CobordantSequence`) with centres
`(K_i, d_i)` on `W_i` (`0 ≤ i < n`), blow-ups `σ_{i+1} : W_{i+1} → W_i` and composites
`σ_{i,0} = σ_1 ∘ ⋯ ∘ σ_i : W_i → W_0`. Its *untouched locus* is the subset
`U = W_0 ∖ ⋃_{i < n} σ_{i,0}(V(K_i))` of `W_0`: the points of `W_0` over which no centre of the
sequence lies.

## Main definitions

* `CobordantSequence.untouchedLocus`: the untouched locus `U ⊆ W_0` of a cobordant sequence on
  `W_0`.

## Implementation notes

* A cobordant sequence is an inductive family, so the composites `σ_{i,0}` and the union of the
  images `σ_{i,0}(V(K_i))` are computed together by recursion on the sequence: the empty sequence
  gives `(𝟙, ∅)`, and extending a sequence ending at `W_i` by `σ_{i+1}` along the centre `K_i`
  gives `σ_{i+1,0} = σ_{i+1} ≫ σ_{i,0}` and adds `σ_{i,0}(V(K_i))` to the union. The untouched
  locus is the complement of the union. Here `V(K_i)` is the support of the ideal sheaf `K_i`.
* The untouched locus is only a subset of `W_0`: the cobordant blow-ups are not closed maps, so
  it need not be open.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The *untouched locus* `U = W_0 ∖ ⋃_{i < n} σ_{i,0}(V(K_i))` of the cobordant sequence `S` on
`W_0 = W`, where `K_i^{1/d_i}` is the centre of the `(i+1)`-st blow-up `σ_{i+1} : W_{i+1} ⟶ W_i`
of `S` and `σ_{i,0} = σ_1 ∘ ⋯ ∘ σ_i : W_i ⟶ W_0`. -/
@[mmp "def_tzn1_qt_untouched_locus"]
public noncomputable def CobordantSequence.untouchedLocus {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : Set W :=
  (CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Set W)
    (fun _ ↦ (𝟙 W, ∅))
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
      (σ ≫ ih.1, ih.2 ∪ ih.1.base '' (K.support : Set _))) S).2ᶜ

end MMP

end
