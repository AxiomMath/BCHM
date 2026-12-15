module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeDimensionRank

/-!
# Fibre rank of logarithmic derivations on affine opens of a log smooth scheme

Let `k` be a field of characteristic zero, `B` a `k`-scheme, `(W, D_W, f)` a log smooth `B`-scheme
(`IsLogSmoothOver`), `w ∈ W`, and `c` a toroidal chart at `w` (`ToroidalChartOverBase`) of relative
logarithmic dimension `n` (`ToroidalChartOverBase.relativeLogDimension`). For affine opens
`Spec R ⊆ B` and `Spec A ⊆ f⁻¹(Spec R)` with `w ∈ Spec A`, the fibre `κ(w) ⊗_A 𝒟_{W/B}(Spec A)` of
the module of logarithmic derivations relative to `B` has dimension `n` over `κ(w)`.

## Main results

* `ToroidalChartOverBase.relativeLogDimension_eq_finrank_logDerivations_of_le`: the relative
  logarithmic dimension of `c` is `dim_{κ(w)} κ(w) ⊗_A 𝒟_{W/B}(Spec A)` for every affine open
  `Spec A ∋ w` lying over an affine open of `B`.

## Implementation notes

* As in `IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations`, the sections of
  `𝒟_{W/B}` over an affine open `Spec A ⊆ W` are recorded as the `A`-span of the derivations of
  `A = Γ(W, Spec A)` induced on global sections, through `Scheme.Opens.topIso`, by the logarithmic
  derivations (`IsLogDerivation`) of the open subscheme `Spec A`. The map `A → κ(w)` is
  `Scheme.evaluation`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here `k` is any field of characteristic
  zero. Some such hypothesis is needed: over a field of characteristic `p`, the chart
  `k[s] → k[t]`, `s ↦ tᵖ` has relative logarithmic dimension `0`, while `t d/dt` is a nonzero
  logarithmic derivation relative to `k[s]`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite TensorProduct

universe u

namespace MMP

/-- Let `(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero, `c` a
toroidal chart at `w ∈ W`, and `Spec R ⊆ B`, `Spec A ⊆ f⁻¹(Spec R)` affine opens with
`w ∈ Spec A`. Then the relative logarithmic dimension of `c` is
`dim_{κ(w)} κ(w) ⊗_A 𝒟_{W/B}(Spec A)`. -/
@[mmp "lem_tzn1_al_chart_dimension_rank_fibre"]
public theorem ToroidalChartOverBase.relativeLogDimension_eq_finrank_logDerivations_of_le
    {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {w : W} (c : ToroidalChartOverBase sB DB f DW w) (R : B.affineOpens) (A : W.affineOpens)
    (hA : A.1 ≤ f ⁻¹ᵁ R.1) (hw : w ∈ A.1) :
    letI : Algebra Γ(W, A.1) (W.residueField w) := (W.evaluation A.1 w hw).hom.toAlgebra
    c.relativeLogDimension = Module.finrank (W.residueField w)
      (W.residueField w ⊗[Γ(W, A.1)]
        Submodule.span Γ(W, A.1)
          {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
            ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
                (A.1.ι ≫ f).c,
              IsLogDerivation (DW.comap A.1.ι) δ ∧
                ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}) := by
  exact c.relativeLogDimension_eq_finrank_logDerivations hW A hw

end MMP
