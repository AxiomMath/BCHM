module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Defs

/-!
# Homogenized sums of marked ideals

Let `(ℐ_i, a_i)_{i ∈ ι}` be a finite family of marked ideals on a scheme `W` and let `c` be a
natural number. Put `Λ = {l ∈ ℕ^ι : ∑_i l_i a_i = c}`. The *homogenized sum of weight `c`* is
the marked ideal
`Σ_c((ℐ_i, a_i)_i) = (∑_{l ∈ Λ} ∏_i ℐ_i ^ {l_i}, c)`.
When every `a_i ≥ 1` the index set `Λ` is finite, since each `l_i ≤ c`.

## Main definitions

* `MarkedIdeal.homogenizedSum c 𝔞`: the homogenized sum of weight `c` of a finite family
  `𝔞 : ι → MarkedIdeal W`.

## Implementation notes

* The sum of ideal sheaves is their supremum: `Scheme.IdealSheafData` is an idempotent
  semiring with `ℐ + 𝒥 = ℐ ⊔ 𝒥`. A sum over a finite set `s` is `s.sup`, by definition. So the
  ideal of `Σ_c` is the supremum of the products `∏_i ℐ_i ^ {l_i}` over `l ∈ Λ`. For finite `Λ`
  this is the finite sum `∑_{l ∈ Λ} ∏_i ℐ_i ^ {l_i}`. In general it is the ideal sheaf generated
  by all the products.
* `Σ_c` is defined for arbitrary weights `a_i` and `c`. The condition `a_i ≥ 1` makes `Λ`
  finite, and `a_i ∣ c` puts `(c / a_i) • e_i` in `Λ`; neither is needed to form `Σ_c`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.1 (homogenized addition)
-/

@[expose] public section

open AlgebraicGeometry

universe u v

namespace MMP

namespace MarkedIdeal

variable {W : Scheme.{u}} {ι : Type v} [Fintype ι]

/-- The *homogenized sum of weight `c`* of a finite family of marked ideals `(ℐ_i, a_i)_i`:
the marked ideal `(∑_{l ∈ Λ} ∏_i ℐ_i ^ {l_i}, c)`, where `Λ = {l : ι → ℕ | ∑_i l_i a_i = c}`.
The sum of ideal sheaves over `Λ` is their supremum; it is a finite sum when every `a_i ≥ 1`. -/
@[mmp "def_tzn1_mk_homogenized_sum"]
public def homogenizedSum (c : ℕ) (𝔞 : ι → MarkedIdeal W) : MarkedIdeal W :=
  ⟨⨆ (l : ι → ℕ) (_ : ∑ i, l i * (𝔞 i).m = c), ∏ i, (𝔞 i).I ^ l i, c⟩

/-- The ideal of the homogenized sum of weight `c` is the supremum of the products
`∏ i, (𝔞 i).I ^ l i` over `l` with `∑ i, l i * (𝔞 i).m = c`. -/
@[simp]
public theorem homogenizedSum_I (c : ℕ) (𝔞 : ι → MarkedIdeal W) :
    (homogenizedSum c 𝔞).I =
      ⨆ (l : ι → ℕ) (_ : ∑ i, l i * (𝔞 i).m = c), ∏ i, (𝔞 i).I ^ l i :=
  rfl

/-- The marking of the homogenized sum of weight `c` is `c`. -/
@[simp]
public theorem homogenizedSum_m (c : ℕ) (𝔞 : ι → MarkedIdeal W) :
    (homogenizedSum c 𝔞).m = c :=
  rfl

end MarkedIdeal

end MMP

end
