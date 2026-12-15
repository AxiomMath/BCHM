module
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import MMP.Attr

/-!
# The torus-invariant logarithmic top form

Let `M` be a lattice and `ℂ(M)` the fraction field of the group algebra `ℂ[M]`, and write `χ^m`
for the character `AddMonoidAlgebra.of' ℂ M m` of `m ∈ M`. For a basis `m₁, …, mₙ` of `M` the
characters `χ^{mᵢ}` are units of `ℂ[M]`, and `θ = dχ^{m₁}/χ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}/χ^{mₙ}` is an
element of `Ω^n_{ℂ(M)/ℂ} = ⋀^n_{ℂ(M)} Ω_{ℂ(M)/ℂ}`, where `d` is `KaehlerDifferential.D` and the
wedge product is `exteriorPower.ιMulti`.

## Main definitions

* `logForm R K m`: for a family `m : Fin n → M` and an `R`-algebra `K` that is also an
  `R[M]`-algebra, the wedge product `⋀ᵢ dχ^{mᵢ}/χ^{mᵢ}` in `⋀[K]^n Ω[K⁄R]`.

## Implementation notes

The quotient `dχ^m/χ^m` is written `χ^{-m} • dχ^m`. Since `χ^m χ^{-m} = χ^0 = 1` in `R[M]`,
this is the same element as `(χ^m)⁻¹ • dχ^m` whenever `K` is a field, and no inverse is needed.
For this reason `K` can be any `R[M]`-algebra. The case treated in [CLS11] is `R = ℂ`,
`K = ℂ(M)` (for example `FractionRing (AddMonoidAlgebra ℂ M)`) and `m` a basis of `M`, written
`⇑b` for `b : Module.Basis (Fin n) ℤ M`. The definition needs neither that `m` is a basis nor
that the two algebra structures on `K` are compatible.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §8.2
-/

@[expose] public section

namespace MMP

variable {M : Type*} [AddCommGroup M]

/-- The logarithmic form `dχ^{m₁}/χ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}/χ^{mₙ}` in `⋀[K]^n Ω[K⁄R]` attached to a
family `m : Fin n → M`, where `K` is an `R[M]`-algebra. Here `dχ^m/χ^m` is `χ^{-m} • dχ^m`. -/
@[mmp "def_tsr_log_form"]
public noncomputable def logForm (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [Algebra (AddMonoidAlgebra R M) K] {n : ℕ} (m : Fin n → M) : ⋀[K]^n (Ω[K⁄R]) :=
  exteriorPower.ιMulti K n fun i =>
    algebraMap (AddMonoidAlgebra R M) K (AddMonoidAlgebra.of' R M (-m i)) •
      KaehlerDifferential.D R K
        (algebraMap (AddMonoidAlgebra R M) K (AddMonoidAlgebra.of' R M (m i)))

end MMP

end
