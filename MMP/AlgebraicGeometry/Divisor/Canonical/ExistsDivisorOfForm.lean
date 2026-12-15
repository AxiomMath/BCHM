module
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator

/-!
# Canonical divisors are divisors of rational top forms

Let `X` be a normal variety of dimension `n` over a perfect field `k` and `K` a canonical divisor
of `X`. Then `K = div(ω)` for a nonzero rational `1`-canonical form `ω ∈ Ω^n_{k(X)/k}`. Indeed,
for any nonzero `ω₀` the divisor `div(ω₀)` is canonical, so `K - div(ω₀) = div(ψ)` for some
`ψ ∈ k(X)^×`, as canonical divisors are linearly equivalent; then `ω = ψ ω₀` has
`ord_Γ(ω) = v_Γ(ψ) + ord_Γ(ω₀)` along every prime divisor `Γ`, so `div(ω) = K`.

## Main results

* `Mori.Divisor.IsCanonicalDivisor.exists_divisorOfForm_eq`: a canonical divisor `K` of a normal
  variety over a perfect field is `div(ω)` for a nonzero rational `1`-canonical form `ω`.

## Implementation notes

Kollár and Mori work over `ℂ`; the statement here is made over any perfect field `k`, where
canonical divisors are unique up to linear equivalence. Over an imperfect field the statement
fails: the smooth locus may be empty, and then every divisor is canonical, while the divisors of
rational top forms form a single linear equivalence class.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor

/-- **Canonical divisors are divisors of top forms.** On a normal variety `X` over a perfect
field `k`, every canonical divisor `K` is the divisor `div(ω)` of a nonzero rational
`1`-canonical form `ω ∈ Ω^n_{k(X)/k}`. -/
@[mmp "lem_tsr_sing_canonical_form"]
public theorem IsCanonicalDivisor.exists_divisorOfForm_eq {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) :
    ∃ ω : RationalPluriForms sX n 1, ω ≠ 0 ∧ divisorOfForm ω = K := by
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  exact ⟨ω, hω0, DivisorWithCoeffs.ext' fun Γ => by rw [coeff_divisorOfForm, hω]⟩

end MMP.Mori.Divisor
