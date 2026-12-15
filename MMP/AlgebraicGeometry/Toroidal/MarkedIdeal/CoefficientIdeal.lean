module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSum

/-!
# Coefficient ideals of marked ideals

Let `(W, D_W, f)` be a log smooth `B`-scheme, `(ℐ, a)` a marked ideal on `W` with `a ≥ 1`, and
`𝓕 ⊆ 𝒟_{W/B}` a submodule of finite type. The *coefficient ideal* of `(ℐ, a)` with respect to
`𝓕` is the homogenized sum of weight `a!`
`𝒞_𝓕(ℐ, a) = Σ_{a!}((𝓕^{(≤ i)}(ℐ), a - i)_{0 ≤ i ≤ a - 1})`,
which makes sense because every `a - i` with `0 ≤ i ≤ a - 1` divides `a!`. For `𝓕 = 𝒟_{W/B}`
it is written `𝒞(ℐ, a)`.

## Main definitions

* `MarkedIdeal.coefficientIdeal`: the coefficient ideal `𝒞_𝓕(ℐ, a)` of a marked ideal with respect
  to `𝓕`; with the default `𝓕` it is `𝒞(ℐ, a)`.

## Implementation notes

* The family `(𝓕^{(≤ i)}(ℐ), a - i)_{0 ≤ i ≤ a - 1}` is indexed by `i : Fin a`, and the
  derivative ideals are `logDerivativeIdeal`, with its encoding of `𝓕` as a family of sets of
  local log derivations (the default being all of `𝒟_{W/B}`).
* Neither `a ≥ 1` nor finite type of `𝓕` is needed to form the marked ideal; they are hypotheses
  of the results about it. For `a = 0` the family is empty and the construction returns the
  homogenized sum of weight `1` of the empty family.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.3
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §6.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- The *coefficient ideal* `𝒞_𝓕(ℐ, a)` of a marked ideal `𝔞 = (ℐ, a)` on a `B`-scheme `W` with
boundary `D_W`: the homogenized sum of weight `a!` of the marked ideals
`(𝓕^{(≤ i)}(ℐ), a - i)` for `0 ≤ i ≤ a - 1`. With the default `𝓕` this is `𝒞(ℐ, a)`. -/
@[mmp "def_tzn1_mk_coefficient_ideal"]
public noncomputable def coefficientIdeal {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W)
    (F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c) :=
      fun _ ↦ Set.univ) :
    MarkedIdeal W :=
  homogenizedSum 𝔞.m.factorial
    (fun i : Fin 𝔞.m ↦ (⟨logDerivativeIdeal f DW i 𝔞.I F, 𝔞.m - i⟩ : MarkedIdeal W))

/-- The marking of the coefficient ideal `𝒞_𝓕(ℐ, a)` is `a!`. -/
@[simp]
public theorem coefficientIdeal_m {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (𝔞 : MarkedIdeal W)
    (F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)) :
    (coefficientIdeal f DW 𝔞 F).m = 𝔞.m.factorial :=
  rfl

end MarkedIdeal

end MMP

end
