module
public import MMP.Formalized.def_voc_very_general
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.DualClosedPoints

/-!
# Sets containing every general ample `ℚ`-divisor

Let `X` be a normal projective variety over an algebraically closed field `k`. A set `𝒜` of
`ℚ`-divisors on `X` *contains every general ample `ℚ`-divisor* if for every integer `m ≥ 1` and
every Cartier divisor `H` on `X` with `𝒪_X(H)` very ample, the closed points `A'` of the complete
linear system `|H| = ℙ(H⁰(X, 𝒪_X(H)))` with `(1 / m) A' ∈ 𝒜` form a very general subset of `|H|`.

## Main definitions

* `BCHM.ContainsGeneralAmple`: the set `𝒜` contains every general ample `ℚ`-divisor.

## Implementation notes

The linear system `|H|` is the projective space of lines in `W = H⁰(X, 𝒪_X(H))`, realised as the
scheme `AlgebraicGeometry.projectiveSpaceOfModule k (Module.Dual k W) = Proj (Sym_k W^∨)`. Its
closed points are the lines in `W^∨∨ ≅ W`
(`AlgebraicGeometry.ProjectiveSpaceOfModule.closedPointsEquivDual` composed with
`Module.evalEquiv`), so a closed point is a line `k σ` spanned by a nonzero section `σ`, and the
member of `|H|` it represents is the divisor of zeros `A' = (σ)₀ = div σ + H`
(`Mori.Divisor.zeroDivisor`). `BCHM.ContainsGeneralAmple` asks for `(1 / m) A' ∈ 𝒜` for every
nonzero `σ` spanning the line, which makes no choice of representative; the divisor of zeros does
not depend on it.

The space `W` is a `k`-vector space through `Mori.scalarsToGlobalSections`. Since `X` is proper,
`W` is finite-dimensional; `BCHM.ContainsGeneralAmple` takes this finiteness as a hypothesis on
`W`, so that projectivity of `X` is not needed to state it. Very ampleness of `𝒪_X(H)` is
`Intersection.IsVeryAmple` for the structure morphism `X ⟶ Spec k`. Very generality is
`IsVeryGeneral` on the underlying space of `|H|`, whose closed points are the ones that matter. The
field `k` is any algebraically closed field; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1, after Definition 1.1.4
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

/-- A set `𝒜` of `ℚ`-divisors on a normal variety `X` over an algebraically closed field `k`
*contains every general ample `ℚ`-divisor* if for every integer `m ≥ 1` and every Cartier divisor
`H` with `𝒪_X(H)` very ample (and `W = H⁰(X, 𝒪_X(H))` finite-dimensional, as it is for `X`
projective), the closed points of `|H| = ℙ(W)` represented by sections `σ ≠ 0` whose divisor of
zeros `A' = (σ)₀` has `(1 / m) A' ∈ 𝒜` form a very general subset of `|H|`. -/
@[mmp "def_bqp_general_ample"]
public def ContainsGeneralAmple {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X] (𝒜 : Set (QDivisor X)) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ H : Divisor X, H.IsCartier →
    (letI : X.Over (Spec (.of k)) := ⟨sX⟩
     MMP.Intersection.IsVeryAmple k H.divisorialSheaf) →
    letI : Module k (H.divisorialSubmodule ⊤) := Module.compHom _ (scalarsToGlobalSections k sX)
    ∀ _ : Module.Finite k (H.divisorialSubmodule ⊤),
      IsVeryGeneral {p : projectiveSpaceOfModule k (Module.Dual k (H.divisorialSubmodule ⊤)) |
        ∀ hp : IsClosed {p}, ∀ (σ : H.divisorialSubmodule ⊤) (hσ : σ ≠ 0),
          Projectivization.mapEquiv (Module.evalEquiv k (H.divisorialSubmodule ⊤)).symm
              ((ProjectiveSpaceOfModule.closedPointsEquivDual k _).symm ⟨p, hp⟩) =
            Projectivization.mk k σ hσ →
          ((m : ℚ)⁻¹) • Divisor.toQDivisor (H.zeroDivisor σ hσ) ∈ 𝒜}

end MMP.BCHM

end
