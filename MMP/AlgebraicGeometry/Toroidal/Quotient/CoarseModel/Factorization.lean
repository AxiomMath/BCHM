module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs

/-!
# Factorization of the log smooth coarse model

Consider a cobordant sequence `(W_n, T_n) → ⋯ → (W_0, 1)` with composite of blow-ups
`σ_{n,0} : W_n → W_0`, a `T_n`-stable closed subscheme `j : Z → W_n`, and a coarse datum
`(Y_n, π_n, ρ_n, Y_Z, ι, π_Z, S, Z^tor, b, Y^tor, π^tor, p)` for `j`. Its log smooth coarse model
`CobordantSequence.CoarseDatum.logSmoothCoarseModel` is a quadruple `(Z♮, D♮, f♮, q)`. Then
`q ∘ π^tor = σ_{n,0} ∘ j ∘ b` as morphisms `Z^tor → W_0`: indeed
`q ∘ π^tor = ρ_n ∘ ι ∘ p ∘ π^tor = ρ_n ∘ ι ∘ π_Z ∘ b = ρ_n ∘ π_n ∘ j ∘ b`.

## Main results

* `CobordantSequence.CoarseDatum.πtor_comp_logSmoothCoarseModel_snd_snd`:
  `π^tor ≫ q = b ≫ j ≫ σ_{n,0}`.

## Implementation notes

* For a coarse datum `d`, the morphism `q` is the third component `d.logSmoothCoarseModel.2.2`
  of the triple `(D♮, f♮, q)`, the torific blow-up `b` is `normalizedBlowUp` along `torificIdeal`,
  and `σ_{n,0}` is the composite of the blow-ups, defined by recursion on the cobordant sequence.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- For the log smooth coarse model `(Z♮, D♮, f♮, q)` of a coarse datum `d` for `Z = H.subscheme`,
`q ∘ π^tor = σ_{n,0} ∘ j ∘ b` as morphisms `Z^tor → W_0`, where `b : Z^tor → Z` is the torific
blow-up, `j = H.subschemeι` and `σ_{n,0}` is the composite of the blow-ups of the cobordant
sequence. -/
@[mmp "lem_tzn1_qt_coarse_model_factorization"]
public theorem CobordantSequence.CoarseDatum.πtor_comp_logSmoothCoarseModel_snd_snd {k : Type u}
    [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {M : Type u} [AddCommGroup M]
    {φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n}
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul}
    {H : X.IdealSheafData}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (d : S.CoarseDatum M φ hφ H) :
    d.πtor ≫ d.logSmoothCoarseModel.2.2 =
      normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
          d.finite_irreducibleComponents ≫ H.subschemeι ≫
        CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S := by
  show d.πtor ≫ d.p ≫ d.ι ≫ d.ρn = _
  rw [reassoc_of% d.πtor_comp_p, reassoc_of% d.πZ_comp_ι, d.πn_comp_ρn]

end MMP

end
