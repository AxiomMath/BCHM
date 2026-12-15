module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.CoarseDatum

/-!
# The log smooth coarse model of a coarse datum

We define the log smooth coarse model of a coarse datum (`CobordantSequence.CoarseDatum`) of a
cobordant sequence (`CobordantSequence`).

Consider a cobordant sequence `(W_n, T_n) → ⋯ → (W_0, 1)` on a log smooth `B`-scheme
`(W_0, D_{W_0}, f_0)`, where `W_n` carries an action of the torus `T_n` and has boundary `D_{W_n}`,
a `T_n`-stable closed subscheme `Z ⊆ W_n` with boundary `D_Z = (D_{W_n} ∩ Z)_red`, and a coarse
datum `d` for `Z`. The datum `d` provides a projective morphism `ρ_n : Y_n → W_0` from a good
quotient of `W_n`, a closed immersion `ι : Y_Z → Y_n` of a good quotient of `Z`, the torific
blow-up `b : Z^tor → Z` of `(Z, D_Z)` with boundary `D^tor` (`torificBoundary`), a good quotient
`π^tor : Z^tor → Y^tor` and a projective morphism `p : Y^tor → Y_Z`. The *log smooth coarse
model* of `d` is the quadruple `(Z♮, D♮, f♮, q)` where
* `Z♮ = Y^tor`;
* `D♮ = (closure of π^tor(D^tor))_red ⊆ Y^tor`;
* `q = ρ_n ∘ ι ∘ p : Z♮ → W_0`;
* `f♮ = f_0 ∘ q : Z♮ → B`.

## Main definitions

* `CobordantSequence.CoarseDatum.logSmoothCoarseModel d`: the triple `(D♮, f♮, q)` of the log
  smooth coarse model of the coarse datum `d`, whose underlying scheme is `Z♮ = d.Ytor`.

## Implementation notes

* The underlying scheme `Z♮` is the field `Ytor` of the coarse datum, so the definition records
  only the remaining data `(D♮, f♮, q)`, as a triple of objects living on `d.Ytor`.
* The reduced closed subscheme `D♮` is recorded by its ideal sheaf, the vanishing ideal
  (`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`) of the closure of the image under
  `π^tor` of the support of `D^tor`; a vanishing ideal is radical, which is the reduced structure.
* The boundary of `Z` is `D_Z = (D_{W_n}.comap j).radical`, the radical of the pullback of
  `D_{W_n}` along the closed immersion `j : Z → W_n`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  TopologicalSpace

universe u

namespace MMP

/-- The *log smooth coarse model* `(Z♮, D♮, f♮, q)` of a coarse datum `d` for `Z = H.subscheme`:
its underlying scheme is `Z♮ = d.Ytor`, and this is the triple `(D♮, f♮, q)` with
`D♮ = (closure of π^tor(D^tor))_red`, `f♮ = f_0 ∘ q` and `q = ρ_n ∘ ι ∘ p : Z♮ → W_0`, where
`D^tor` is the boundary of the torific blow-up of `(Z, D_Z)` with `D_Z = (D_{W_n} ∩ Z)_red`. -/
@[mmp "def_tzn1_qt_coarse_model_of_datum"]
public noncomputable def CobordantSequence.CoarseDatum.logSmoothCoarseModel {k : Type u} [Field k]
    {B W : Scheme.{u}}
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
    d.Ytor.IdealSheafData × (d.Ytor ⟶ B) × (d.Ytor ⟶ W) :=
  (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (d.πtor.base ''
      (torificBoundary (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l
        d.finite_irreducibleComponents (DX.comap H.subschemeι).radical).support)),
    d.p ≫ d.ι ≫ d.ρn ≫ f,
    d.p ≫ d.ι ≫ d.ρn)

end MMP

end
