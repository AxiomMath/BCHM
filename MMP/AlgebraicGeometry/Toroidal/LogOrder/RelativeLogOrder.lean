module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal

/-!
# Relative logarithmic order of an ideal sheaf

Let `f : W ⟶ B` be a morphism of schemes, `D_W` an ideal sheaf on `W`, `ℐ ⊆ 𝒪_W` an ideal sheaf
and `w ∈ W` a point. The *relative logarithmic order* of `ℐ` at `w` is
`logord_{ℐ/B}(w) = min {a ∈ ℕ : 𝒟^{(≤ a)}_{W/B}(ℐ)_w = 𝒪_{W,w}}`, the least order of a
logarithmic differential operator needed to produce a unit from `ℐ` near `w`, and `∞` if no such
`a` exists. Here `𝒟^{(≤ a)}_{W/B}(ℐ)` is the derivative ideal `logDerivativeIdeal`.

## Main definitions

* `logOrder`: the relative logarithmic order `logord_{ℐ/B}(w) ∈ ℕ∞`.

## Implementation notes

* The value lives in `ℕ∞`; it is the infimum of the natural numbers `a` with
  `𝒟^{(≤ a)}_{W/B}(ℐ)_w = 𝒪_{W,w}`, so the empty infimum gives `⊤ = ∞`.
* The stalk `𝒟^{(≤ a)}_{W/B}(ℐ)_w` is the ideal `AlgebraicGeometry.IdealSheafData.stalk` of the
  local ring `𝒪_{W,w}`, and the condition `= 𝒪_{W,w}` is that it equals `⊤`.
* Abramovich, Temkin and Włodarczyk state the definition for a log smooth `B`-scheme
  `(W, D_W, f)` (`IsLogSmoothOver`); like `logDerivativeIdeal`, it makes sense for any morphism
  `f` and any ideal sheaf `D_W`, and log smoothness is not assumed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The *relative logarithmic order* `logord_{ℐ/B}(w)` of an ideal sheaf `ℐ` on a `B`-scheme
`f : W ⟶ B` with boundary ideal `D_W` at a point `w`: the least `a : ℕ` such that the stalk at `w`
of the derivative ideal `𝒟^{(≤ a)}_{W/B}(ℐ)` is the whole local ring `𝒪_{W,w}`, and `⊤` if there
is no such `a`. -/
@[mmp "def_tzn1_or_log_order"]
public noncomputable def logOrder {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (I : W.IdealSheafData) (w : W) : ℕ∞ :=
  ⨅ (a : ℕ) (_ : IdealSheafData.stalk (logDerivativeIdeal f DW a I) w = ⊤), (a : ℕ∞)

end MMP

end
