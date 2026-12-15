module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs

/-!
# The untouched open of a cobordant sequence

Let `k` be a field, `B` a `k`-scheme with a divisor `D_B`, `W` a scheme with an ideal sheaf `D_W`,
and `f : W ⟶ B` a morphism of schemes with `(W, D_W)` log smooth over `(B, D_B)`
(`IsLogSmoothOver`). A cobordant sequence `S` (`CobordantSequence`) of length `n` on `W` is a chain
of cobordant blow-ups (`IsCobordantBlowup`) `σ_{i+1} : W_{i+1} → W_i` (`0 ≤ i < n`, `W_0 = W`),
with `σ_{i+1}` the blow-up along a toroidal centre `K_i^{1/d_i}` (`IsToroidalCentre`) for an ideal
sheaf `K_i` on `W_i` and a natural number `d_i`. The *untouched open* of `S` is the open subscheme
`O_n ⊆ W_n` of the points whose image in `W_i` lies outside the support `V(K_i)` of `K_i` for every
`i < n`. Equivalently, `O_0 = W_0` and `O_{i+1} = σ_{i+1}⁻¹(O_i ∖ V(K_i))`.

## Main definitions

* `CobordantSequence.untouchedOpen`: the untouched open `O_n ⊆ W_n` of a cobordant sequence ending
  at `W_n`.

## Implementation notes

* The untouched open is defined by recursion on the cobordant sequence. The open `O_i ∖ V(K_i)`
  is the meet of `O_i` with the complement of the support of the ideal sheaf `K_i`, and the
  preimage `σ_{i+1}⁻¹(U)` of an open `U ⊆ W_i` is the open `σ_{i+1} ⁻¹ᵁ U` of `W_{i+1}`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The *untouched open* `O_n ⊆ W_n` of the cobordant sequence `S` on `W` ending at `W_n = X`:
`O_0 = W` and `O_{i+1} = σ_{i+1}⁻¹(O_i ∖ V(K_i))`, where `K_i^{1/d_i}` is the centre of the
`(i+1)`-st blow-up `σ_{i+1} : W_{i+1} ⟶ W_i` of `S`. -/
@[mmp "def_tzn1_al_untouched_open"]
public def CobordantSequence.untouchedOpen {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} :
    CobordantSequence sB DB f DW n X fX DX act s → X.Opens
  | .nil _ => ⊤
  | .snoc S K _ _ _ _ σ _ _ _ _ _ _ _ => σ ⁻¹ᵁ (S.untouchedOpen ⊓ K.support.compl)

end MMP

end
