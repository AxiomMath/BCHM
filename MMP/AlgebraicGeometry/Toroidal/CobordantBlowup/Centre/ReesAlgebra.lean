module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal

/-!
# The Rees algebra of a fractional ideal `K^{1/d}`

Let `X` be a scheme, `K ⊆ 𝒪_X` a quasi-coherent ideal sheaf and `d` a natural number. For `e ∈ ℤ`
let `J_e = J_e(K, d)` be the ideal sheaf of sections of weight `e` of `J = K^{1/d}`
(`weightedSectionIdeal`): its sections over an affine open `U` are the `g ∈ 𝒪_X(U)` with `g^d` in
the integral closure of `K^e(U)` for `e ≥ 1`, and `J_e = 𝒪_X` for `e ≤ 0`. Let `s` be an
indeterminate of degree `-1`, so that `𝒪_X[s, s⁻¹]` is `ℤ`-graded with `𝒪_X` in degree `0` and
`g s^{-e}` of degree `e`. The *Rees algebra* of `J` is the graded `𝒪_X`-submodule
`A(J) = ⨁_{e ∈ ℤ} J_e s^{-e} ⊆ 𝒪_X[s, s⁻¹]`, whose component of degree `e` is `J_e s^{-e}`.

## Main definitions

* `weightedReesAlgebra K d U`: the sections `A(K^{1/d})(U)` of the Rees algebra of `K^{1/d}` over
  an affine open `U`, as a `Γ(X, U)`-submodule of the Laurent polynomial ring `Γ(X, U)[s, s⁻¹]`.

## Implementation notes

* The Laurent polynomial ring `Γ(X, U)[T;T⁻¹]` is `Γ(X, U)[s, s⁻¹]` with `T = s`. A Laurent
  polynomial `f = ∑ₙ fₙ sⁿ` lies in `A(J)(U)` iff its coefficient of `s^{-e}`, the component of
  degree `e`, lies in `J_e(U)` for every `e ∈ ℤ`. Since `J_e = 𝒪_X` for `e ≤ 0`, this places no
  condition on the coefficients of `s^n` with `n ≥ 0`.
* `A(J)` is defined by its sections over affine opens, as for
  `AlgebraicGeometry.Scheme.IdealSheafData`. Its multiplicativity (`J_e J_f ⊆ J_{e+f}`) and its
  compatibility with localization at basic opens, which make it a quasi-coherent graded
  `𝒪_X`-subalgebra of `𝒪_X[s, s⁻¹]`, are properties of these submodules and not part of the
  definition.
* `A(J)` is defined for an arbitrary scheme `X`, quasi-coherent ideal sheaf `K` and `d : ℕ`; it
  does not require `X` to be noetherian, `K` to be coherent or `d ≥ 1`.
* Mathlib's `reesAlgebra I` is the ordinary Rees algebra `⨁_{n ≥ 0} Iⁿ tⁿ` of a single ideal, with
  no components of negative degree, so it is a different object from `A(J)`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The *Rees algebra* `A(K^{1/d}) = ⨁_{e ∈ ℤ} J_e(K, d) s^{-e}` of `K^{1/d}`, over an affine open
`U`: the `Γ(X, U)`-submodule of Laurent polynomials `f ∈ Γ(X, U)[s, s⁻¹]` (with `T = s`) whose
coefficient of `s^{-e}`, the component of degree `e`, lies in the ideal of sections of weight `e`
`J_e(K, d)(U)` for every `e ∈ ℤ`. -/
@[mmp "def_tzn1_cb_rees_algebra"]
public noncomputable def weightedReesAlgebra {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) : Submodule Γ(X, U) Γ(X, U)[T;T⁻¹] where
  carrier := {f | ∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K d e).ideal U}
  add_mem' {f g} hf hg e := by simpa using add_mem (hf e) (hg e)
  zero_mem' e := by simp
  smul_mem' r f hf e := by simpa [smul_eq_mul] using Ideal.mul_mem_left _ r (hf e)

/-- A Laurent polynomial lies in the Rees algebra over `U` iff its coefficient of `s^{-e}` lies in
`J_e(U)` for every `e`. -/
@[simp]
public theorem mem_weightedReesAlgebra_iff {X : Scheme.{u}} {K : X.IdealSheafData} {d : ℕ}
    {U : X.affineOpens} {f : Γ(X, U)[T;T⁻¹]} :
    f ∈ weightedReesAlgebra K d U ↔
      ∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K d e).ideal U := Iff.rfl

end MMP

end
