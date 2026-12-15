module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjectiveComp

/-!
# Projectivity of the log smooth coarse model

Let `W_0` be a scheme over a base scheme `B`, let `W_n` be the last scheme of a cobordant
sequence of length `n` on `W_0`, with its action of the torus `T_n = 𝔾_mⁿ`, and let `d` be a
coarse datum for a `T_n`-stable closed subscheme `Z` of `W_n`. The datum `d` provides a
projective morphism `ρ_n : Y_n → W_0` from a good quotient `Y_n` of `W_n`, a closed immersion
`ι : Y_Z → Y_n` of a good quotient `Y_Z` of `Z`, and a scheme `Z♮` with a projective morphism
`p : Z♮ → Y_Z`. The log smooth coarse model of `d`
(`CobordantSequence.CoarseDatum.logSmoothCoarseModel`) consists of the scheme `Z♮`, a reduced
boundary `D♮` on `Z♮`, a morphism `f♮ : Z♮ → B` and the morphism `q = ρ_n ∘ ι ∘ p : Z♮ → W_0`.
Then `q` is projective (`IsGrothendieckProjective`): the closed immersion `ι` is finite and `ρ_n`
is projective, so `ρ_n ∘ ι` is projective, and `p` is projective, so `q = (ρ_n ∘ ι) ∘ p` is
projective.

## Main results

* `CobordantSequence.CoarseDatum.isGrothendieckProjective_logSmoothCoarseModel`: the morphism
  `q : Z♮ → W_0` of the log smooth coarse model is projective.

## Implementation notes

Włodarczyk [Cobordant blow-ups] works with schemes of finite type over `ℂ` and a quasi-projective
`W_0`. A composite of projective morphisms is projective over a quasi-compact quasi-separated base
[Stacks, Tag 0C4P], and this is the only property of `W_0` the argument uses, so the lemma assumes
`CompactSpace W_0` and `QuasiSeparatedSpace W_0` in place of quasi-projectivity.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
* [Stacks, Tag 0C4P]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **The coarse model is projective over the base scheme.** For a coarse datum `d` over a
quasi-compact quasi-separated `W_0`, the morphism `q = ρ_n ∘ ι ∘ p : Z♮ → W_0` of the log smooth
coarse model of `d` is projective. -/
@[mmp "lem_tzn1_qt_coarse_model_projective"]
public theorem CobordantSequence.CoarseDatum.isGrothendieckProjective_logSmoothCoarseModel
    {k : Type u} [Field k] {B W : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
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
    IsGrothendieckProjective d.logSmoothCoarseModel.2.2 := by
  show IsGrothendieckProjective (d.p ≫ d.ι ≫ d.ρn)
  haveI := d.isClosedImmersion_ι
  have h1 := isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective
    (Or.inl (inferInstance : IsFinite d.ι)) d.isGrothendieckProjective_ρn
  exact isGrothendieckProjective_comp_of_isFinite_or_isGrothendieckProjective
    (Or.inr d.isGrothendieckProjective_p) h1

end MMP

end
