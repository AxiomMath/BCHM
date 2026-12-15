module
public import MMP.AlgebraicGeometry.Divisor.InvertibleSheafOfEffective
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.GysinZeroSectionDischarge
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic

/-!
# A nonzero section of a line bundle cuts out an effective Cartier divisor

Let `X` be an integral scheme, `M` an invertible `𝒪_X`-module and `σ` a global section of `M`
whose zero scheme `Z(σ)` is not all of `X`. On an open `U` trivializing `M`, the section `σ` is a
function `σ_U ∈ 𝒪(U)`, nonzero because `Z(σ) ≠ X`, hence a non-zero-divisor of `𝒪(U)`, which is
an integral domain since `X` is integral. The functions `σ_U` are then the local equations of an
effective Cartier divisor `D` whose closed subscheme is `Z(σ)`, and the invertible sheaf `𝒪_X(D)`
of `D` is isomorphic to `M`.

## Main results

* `CartierDivisor.exists_isEffective_subscheme_eq_zeroScheme`: for a global section `σ` of an
  invertible sheaf `M` on an integral scheme with `Z(σ) ≠ X`, there is an effective Cartier divisor
  `D` with closed subscheme `Z(σ)` and `𝒪_X(D) ≅ M`.

## Implementation notes

The zero scheme `Z(σ)` is `AlgebraicGeometry.zeroScheme X M σ`, a sheaf of ideals of `𝒪_X`. The
condition `Z(σ) ≠ X` says that this ideal sheaf is not the zero ideal sheaf `⊥`. The scheme `X` is
only assumed integral; no base field or finiteness condition is needed.

## References

* R. Hartshorne, *Algebraic Geometry*, II.6.13–6.15.
* W. Fulton, *Intersection Theory*, Appendix B.4.5.
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.CartierDivisor

/-- Let `X` be an integral scheme, `M` an invertible `𝒪_X`-module and `σ ∈ Γ(X, M)` a section whose
zero scheme `Z(σ)` is not `X`. Then there is an effective Cartier divisor `D` on `X` whose closed
subscheme is `Z(σ)` and whose invertible sheaf `𝒪_X(D)` is isomorphic to `M`. -/
@[mmp "lem_mmp_foundation_nonzero_section_effective_cartier"]
public theorem exists_isEffective_subscheme_eq_zeroScheme {X : Scheme.{u}} [IsIntegral X]
    (M : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (σ : Γ(M, ⊤)) (hσ : zeroScheme X M σ ≠ ⊥) :
    ∃ (D : X.CartierDivisor) (hD : MMP.Intersection.IsEffective D),
      subscheme D hD = zeroScheme X M σ ∧ Nonempty (MMP.CartierDivisor.sheaf D ≅ M) := by
  have hne : σ ≠ 0 := by
    rintro rfl
    exact hσ (Stacks.Divisors.zeroScheme_zero_eq_bot M)
  set t := Stacks.SheafOfModules.sectionsOfTop M σ
  have hevaltop : t.eval (Opposite.op ⊤) = σ := Stacks.SheafOfModules.sectionsOfTop_eval_top _ σ
  have hne' : t.eval (Opposite.op ⊤) ≠ 0 := by rwa [hevaltop]
  have hreg := isRegularSection_of_eval_top_ne_zero _ _ hne'
  have hZc := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X _ _).2 hreg
  obtain ⟨D, hD, hDZ⟩ :=
    (MMP.CartierDivisor.isEffectiveCartierDivisor_iff_exists_subscheme_eq _).1 hZc
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme X M t hreg).exists
  rw [hevaltop] at hDZ
  refine ⟨D, hD, hDZ, ⟨MMP.CartierDivisor.sheafIsoInvertibleSheaf D hD ≪≫
    eqToIso (congrArg Stacks.Divisors.invertibleSheaf' (hDZ.trans (by rw [hevaltop]))) ≪≫ e⟩⟩

end MMP.CartierDivisor
