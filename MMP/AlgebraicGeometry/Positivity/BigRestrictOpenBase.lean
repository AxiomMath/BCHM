module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Morphisms.DominantMorphismRestrict

/-!
# Bigness over a base is local on a nonempty open of the base

Let `π : X ⟶ U` be a projective morphism from a normal variety `X` to a variety `U`, let
`V ⊆ U` be an open subset with `π⁻¹(V)` nonempty, and let `π|_V : π⁻¹(V) ⟶ V` be the
restriction. An `ℝ`-divisor `D` on `X` is big over `U` along `π` if and only if its restriction
`D|_{π⁻¹(V)}` is big over `V` along `π|_V`. Indeed `π` is dominant exactly when `π|_V` is, the
open subschemes `π⁻¹(V)` and `V` have the dimensions of `X` and `U`, and the generic fibre of
`π|_V` is that of `π`, so the numbers `h⁰_η(𝒪(⌊mD⌋))` agree for every `m`.

## Main results

* `Mori.RDivisor.isBigOver_restrictOpen_iff`: `D|_{π⁻¹(V)}` is big over `V` along `π|_V` if and
  only if `D` is big over `U` along `π`.

## Implementation notes

[BCHM, §3.1] states this equivalence for normal varieties `X̄ ⟶ Ū` over `ℂ` and a nonempty open
`U ⊆ Ū`. Here the field `k` is arbitrary, `U` is an integral scheme locally of finite type over `k`
(its normality is not used), and `X` is an integral, locally Noetherian normal scheme; `X` is then
locally of finite type over `k` through the projective morphism `π`. The open `V` is asked to have
nonempty preimage `π⁻¹(V)`, so that `π⁻¹(V)` is integral and `ℝ`-divisors on it make sense; this
holds whenever `V` is nonempty and `π` is dominant, and when `π` is not dominant both sides are
false. The restriction of `D` is `Mori.DivisorWithCoeffs.restrictOpen` and the restricted morphism
is `π ∣_ V`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- **Bigness is local on a nonempty open of the base.** Let `π : X ⟶ U` be a projective
morphism from a normal integral scheme `X` to an integral scheme `U` locally of finite type over a
field `k`, and let `V` be an open of `U` with `π⁻¹(V)` nonempty. An `ℝ`-divisor `D` on `X` is big
over `U` along `π` if and only if `D|_{π⁻¹(V)}` is big over `V` along `π|_V`. -/
@[mmp "lem_bqp_restrict_big"]
public theorem isBigOver_restrictOpen_iff {k : Type u} [Field k]
    {X U : Scheme.{u}} {sU : U ⟶ Spec (.of k)} [LocallyOfFiniteType sU] [IsIntegral U]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (V : U.Opens) [Nonempty (π ⁻¹ᵁ V)]
    (D : RDivisor X) :
    IsBigOver (π ∣_ V) (D.restrictOpen (π ⁻¹ᵁ V)) ↔ D.IsBigOver π := by
  haveI : IsProper π := hπ.isProper
  haveI : Nonempty V := ⟨⟨_, (Classical.arbitrary (π ⁻¹ᵁ V)).2⟩⟩
  have hpr : IsGrothendieckProjective (π ∣_ V) :=
    IsProjective.of_isPullback (isPullback_morphismRestrict π V) hπ
  have hdom := isDominant_morphismRestrict_iff π (V.isOpen.dense ⟨_, (Classical.arbitrary V).2⟩)
  have hdimX := Scheme.Opens.topologicalKrullDim_eq_of_locallyOfFiniteType (π ≫ sU) (π ⁻¹ᵁ V)
  have hdimU := Scheme.Opens.topologicalKrullDim_eq_of_locallyOfFiniteType sU V
  have hrank (m : ℕ) := relativeGenericRank_morphismRestrict_roundDown_smul π V D (m : ℝ)
  unfold IsBigOver
  constructor
  · rintro ⟨-, hd, a, b, ha, hb, hlim⟩
    exact ⟨hπ, hdom.1 hd, a, b, hdimX.symm.trans ha, hdimU.symm.trans hb,
      by simpa only [hrank] using hlim⟩
  · rintro ⟨-, hd, a, b, ha, hb, hlim⟩
    exact ⟨hpr, hdom.2 hd, a, b, hdimX.trans ha, hdimU.trans hb,
      by simpa only [hrank] using hlim⟩

end MMP.Mori.RDivisor
