module
public import MMP.Formalized.def_voc_very_general
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.DualClosedPoints

/-!
# Sets containing a very general member of an ample `ℚ`-class

Let `X` be a projective variety over an algebraically closed field `k` and `A₀` an ample
`ℚ`-Cartier `ℚ`-divisor on `X`. A set `𝒢` of `ℚ`-divisors on `X` *contains a very general member
of the class of `A₀`* if for every integer `m ≥ 2` such that `m A₀` is a Cartier divisor `H` with
`𝒪_X(H)` very ample, the closed points `A'` of the complete linear system
`|m A₀| = ℙ(H⁰(X, 𝒪_X(m A₀)))` (the effective divisors linearly equivalent to `m A₀`) with
`(1 / m) A' ∈ 𝒢` form a very general subset of `|m A₀|`.

## Main definitions

* `BCHM.ContainsVeryGeneralMember`: the set `𝒢` contains a very general member of the class of
  `A₀`.

## Implementation notes

The condition "`m A₀` is a Cartier divisor" is the existence of an integral divisor `H` with
`Mori.Divisor.toQDivisor H = m • A₀` and `H` Cartier; such an `H` is unique, so quantifying over
it makes no choice. The linear system `|H|` is the projective space of lines in
`W = H⁰(X, 𝒪_X(H))`, realised as the scheme
`AlgebraicGeometry.projectiveSpaceOfModule k (Module.Dual k W) = Proj (Sym_k W^∨)`. Its closed
points are the lines in `W^∨∨ ≅ W`
(`AlgebraicGeometry.ProjectiveSpaceOfModule.closedPointsEquivDual` composed with
`Module.evalEquiv`), so a closed point is a line `k σ` spanned by a nonzero section `σ`, and the
member of `|H|` it represents is the divisor of zeros `A' = (σ)₀ = div σ + H`
(`Mori.Divisor.zeroDivisor`). The condition is required for every nonzero `σ` spanning the line;
the divisor of zeros does not depend on that choice.

The space `W` is a `k`-vector space through `Mori.scalarsToGlobalSections`. Since `X` is proper,
`W` is finite-dimensional; the definition takes this finiteness as a hypothesis on `W`, so that
projectivity of `X` is not needed to state it. Very ampleness of `𝒪_X(H)` is
`Intersection.IsVeryAmple`. Very generality is `IsVeryGeneral` on the underlying space of `|H|`.
The ampleness and `ℚ`-Cartier hypotheses on `A₀` are not needed to state the condition and are
not assumed. The variety `X` is taken normal, as divisors and their divisorial sheaves are set up
on normal schemes. The field `k` is any algebraically closed field, whereas [BCHM] works over
`ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

/-- A set `𝒢` of `ℚ`-divisors on a normal variety `X` over an algebraically closed field `k`
*contains a very general member of the class of* the `ℚ`-divisor `A₀` if for every integer
`m ≥ 2` and every Cartier divisor `H` with `H = m A₀` and `𝒪_X(H)` very ample (and
`W = H⁰(X, 𝒪_X(H))` finite-dimensional, as it is for `X` projective), the closed points of
`|m A₀| = ℙ(W)` represented by sections `σ ≠ 0` whose divisor of zeros `A' = (σ)₀` has
`(1 / m) A' ∈ 𝒢` form a very general subset of `|m A₀|`. -/
@[mmp "def_bnv_very_general_member"]
public def ContainsVeryGeneralMember {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X] (A₀ : QDivisor X) (𝒢 : Set (QDivisor X)) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ H : Divisor X, Divisor.toQDivisor H = (m : ℚ) • A₀ → H.IsCartier →
    (letI : X.Over (Spec (.of k)) := ⟨sX⟩
     MMP.Intersection.IsVeryAmple k H.divisorialSheaf) →
    letI : Module k (H.divisorialSubmodule ⊤) := Module.compHom _ (scalarsToGlobalSections k sX)
    ∀ _ : Module.Finite k (H.divisorialSubmodule ⊤),
      IsVeryGeneral {p : projectiveSpaceOfModule k (Module.Dual k (H.divisorialSubmodule ⊤)) |
        ∀ hp : IsClosed {p}, ∀ (σ : H.divisorialSubmodule ⊤) (hσ : σ ≠ 0),
          Projectivization.mapEquiv (Module.evalEquiv k (H.divisorialSubmodule ⊤)).symm
              ((ProjectiveSpaceOfModule.closedPointsEquivDual k _).symm ⟨p, hp⟩) =
            Projectivization.mk k σ hσ →
          ((m : ℚ)⁻¹) • Divisor.toQDivisor (H.zeroDivisor σ hσ) ∈ 𝒢}

end MMP.BCHM

end
