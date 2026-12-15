module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DeRham.RationalForms.TopFormDivisor

/-!
# Top forms at the generic point of a prime divisor

Let `X` be a normal variety of dimension `n` over a field `k`, with function field `K = k(X)`,
smooth locus `X_sm` and `Ω^n_K = ⋀ⁿ_K Ω_{K/k}`, and let `E` be a prime divisor of `X` meeting
`X_sm`, i.e. whose generic point `η_E` lies in `X_sm`. The set `S_E ⊆ Ω^n_K` is the image of the
stalk `(Ω^n_{X_sm/k})_{η_E}` under the canonical map to `Ω^n_K`: a germ at `η_E` is sent to its
germ at the generic point of `X`, through `⋀ⁿ Ω_{𝒪_{X,η_E}/k} → Ω^n_K`. It is a subgroup of
`Ω^n_K` (indeed an `𝒪_{X,η_E}`-submodule).

## Main definitions

* `Mori.PrimeDivisor.stalkFormsImage`: the subgroup `S_E` of `Ω^n_{k(X)/k}`.

## Implementation notes

The definition uses neither the normality of `X` nor `n = dim X`: it is stated for any integral
scheme `X` over a field `k`, with the degree `n` a free parameter. The condition that `E` meets
`X_sm` is the hypothesis that the generic point of `E` lies in the open `Mori.smoothLocus sX`; the
point of the scheme `X_sm` over it is then `⟨E.genericPoint, hE⟩`. The canonical map from the stalk
is `Positivity.formsGermFF` at this point, the same map through which
`Mori.RationalTopForms.HasDivisor` sends sections to `Ω^n_K`, and `S_E` is its range.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- **Top forms at the generic point of a prime divisor.** For a prime divisor `E` of `X` whose
generic point lies in the smooth locus `X_sm` of `sX : X ⟶ Spec k`, `S_E` is the image in
`Ω^n_{k(X)/k}` of the stalk of `Ω^n_{X_sm/k}` at the generic point of `E`, under the canonical map
sending a germ to its germ at the generic point of `X`. -/
@[mmp "def_tsr_form_stalk_image"]
public noncomputable abbrev PrimeDivisor.stalkFormsImage (E : PrimeDivisor X)
    (sX : X ⟶ Spec (.of k)) (n : ℕ) (hE : E.genericPoint ∈ smoothLocus sX) :
    AddSubgroup (RationalTopForms sX n) :=
  letI := functionFieldAlgebra sX
  (MMP.Positivity.formsGermFF sX (smoothLocus sX) n ⟨E.genericPoint, hE⟩).range

end MMP.Mori
