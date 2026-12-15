module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.RelativeBaseIdeal
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.FreePart.PullbackLocalGenerator
public import MMP.AlgebraicGeometry.Divisor.FreePart.CounitSurjectiveStalks

/-!
# Principalizing the relative base ideal makes the pull-back relatively free

Let `π : X ⟶ U` be a quasi-compact quasi-separated morphism, `X` normal, `M` a Cartier divisor on
`X` and `𝔟 = 𝔟_π(𝒪_X(M)) ⊆ 𝒪_X` the image of `π^* π_* 𝒪_X(M) ⊗ 𝒪_X(-M) ⟶ 𝒪_X`. If `g : Y ⟶ X`
is a morphism from a normal scheme `Y` and `F` is an effective Cartier divisor on `Y` with
`𝔟 · 𝒪_Y = 𝒪_Y(-F)`, then `g^* M - F` is `(g ≫ π)`-free.

The image of `π^* π_* 𝒪_X(M) ⟶ 𝒪_X(M)` is `𝔟 · 𝒪_X(M)`; pulling back along `g`, which is right
exact, `(g ≫ π)^* π_* 𝒪_X(M)` maps onto `(𝔟 · 𝒪_Y) · 𝒪_Y(g^* M) = 𝒪_Y(g^* M - F)`, and this
surjection factors through the counit `(g ≫ π)^* (g ≫ π)_* 𝒪_Y(g^* M - F) ⟶ 𝒪_Y(g^* M - F)`.

## Main results

* `Mori.Divisor.IsPullback.isRelativelyFreeDivisor_sub`: if `𝔟 · 𝒪_Y = 𝒪_Y(-F)`, then the
  divisor `g^* M - F` is `(g ≫ π)`-free.

## Implementation notes

* [BCHM] states this result for a proper morphism `π` of varieties and a proper birational
  morphism `g` of normal varieties. Of properness of `π` the proof uses only that `π` is
  quasi-compact and quasi-separated: then `π_* 𝒪_X(M)` is quasi-coherent, so the image of
  `π^* π_* 𝒪_X(M) ⟶ 𝒪_X(M)` is quasi-coherent and the stalk of `𝔟` at `x` is the ideal generated
  by the germs of `s / e`, `s` a section of `𝒪_X(M)` over some `π⁻¹ V`; without it `𝔟` can be
  strictly smaller than this stalkwise family, and the hypothesis `𝔟 · 𝒪_Y = 𝒪_Y(-F)` no longer
  controls `g^* s`. Birationality of `g` and integrality do not enter, so `X` and `Y` are only
  locally Noetherian and normal, `g` is an arbitrary morphism, and the pull-back `g^* M` is
  required to exist: `g` maps the generic point of every irreducible component of `Y` outside
  `Supp M` (`hB`), and `g^* M` is a divisor `L` with `Mori.Divisor.IsPullback`.
* `𝔟` is `Intersection.relativeBaseIdeal π 𝒪_X(M)`, and `𝔟 · 𝒪_Y` is its pull-back
  `AlgebraicGeometry.Scheme.IdealSheafData.comap` along `g`, the ideal of the scheme-theoretic
  preimage of `V(𝔟)`. The equality `𝔟 · 𝒪_Y = 𝒪_Y(-F)` of subsheaves of `𝒪_Y` is stated over
  every affine open `V ⊆ Y`: a function on `V` lies in `𝔟 · 𝒪_Y` exactly when, as a rational
  function, it is a section of `𝒪_Y(-F)` over `V`.
* `(g ≫ π)`-freeness of the Cartier divisor `L - F` is the surjectivity of the counit on its
  divisorial sheaf, `Fourfold.IsRelativelyFreeDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

/-- **Principalizing the relative base ideal makes the pull-back relatively free.** Let
`π : X ⟶ U` be a quasi-compact quasi-separated morphism with `X` normal, `M` a Cartier divisor on
`X`, and `𝔟 ⊆ 𝒪_X` the relative base ideal of `𝒪_X(M)` along `π`. Let `g : Y ⟶ X` be a morphism
from a normal scheme `Y` along which `M` pulls back to `L = g^* M`, and `F` an effective Cartier
divisor on `Y` with `𝔟 · 𝒪_Y = 𝒪_Y(-F)`. Then `L - F` is `(g ≫ π)`-free. -/
@[mmp "lem_bsl_free_part_free"]
public theorem Divisor.IsPullback.isRelativelyFreeDivisor_sub {X Y U : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    (π : X ⟶ U) [QuasiCompact π] [QuasiSeparated π] {M : Divisor X} (hM : M.IsCartier) {g : Y ⟶ X}
    {hB : ∀ Z : irreducibleComponents Y, g (componentGenericPoint Y Z) ∉ M.supp}
    {L : Divisor Y} (hL : M.IsPullback g hB L) {F : Divisor Y} (hF₀ : 0 ≤ F)
    (hF : F.IsCartier)
    (hbF : ∀ (V : Y.affineOpens) (a : Γ(Y, V)),
      a ∈ ((Intersection.relativeBaseIdeal π M.divisorialSheaf).comap g).ideal V ↔
        (-F).IsDivisorialSection V ((toRationalFunctionsPresheaf Y).app (op V) a)) :
    Fourfold.IsRelativelyFreeDivisor (g ≫ π) (L - F) := by
  refine Fourfold.epi_counit_of_span_relativeGerms_eq_top (g ≫ π) (L - F).divisorialSheaf ?_
  intro y
  obtain ⟨V, hV, t, ht⟩ :=
    Divisor.IsPullback.exists_span_modGerm_sub_eq_top π hM hL hF₀ hF hbF y
  refine top_le_iff.mp (ht ▸ Submodule.span_mono ?_)
  rintro m rfl
  exact ⟨V, hV, t, rfl⟩

end MMP.Mori
