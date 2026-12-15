module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.SemiampleModel
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.BasepointFree.NefAdjointBigBoundarySemiample

/-!
# Weak log canonical models are semiample models

Let `π : X ⟶ U` be a morphism of normal projective varieties over `ℂ`, `(X, Δ)` a klt pair with
`Δ` big over `U`, and `φ : X ⤏ Y` a weak log canonical model of `K_X + Δ` over `U`. Then `φ` is a
semiample model of `K_X + Δ` over `U`. Indeed `Y` is a projective variety, being projective over
the projective variety `U`; with `Γ = φ_* Δ`, the pair `(Y, Γ)` is klt because `φ` is
`(K_X + Δ)`-non-positive, `Γ` is big over `U` as the push-forward of a big divisor under a
birational contraction, and `K_Y + Γ = φ_* (K_X + Δ)` is nef over `U`. The basepoint-free theorem
for nef adjoint divisors with a big boundary,
`Flips.IsKawamataLogTerminal.isSemiampleOver_of_isBigOver`, then shows that `K_Y + Γ` is semiample
over `U`.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.isSemiampleModel`: a weak log canonical model of
  `K_X + Δ` over `U`, for a klt pair `(X, Δ)` with `Δ` big over `U`, is a semiample model of
  `K_X + Δ` over `U`.

## Implementation notes

All schemes are varieties over `ℂ` through their structure morphisms `s_X`, `s_Y`, `s_U` to
`Spec ℂ`, and `π`, `π_Y` are morphisms over `ℂ`: `π ≫ s_U = s_X` and `π_Y ≫ s_U = s_Y`. The
projectivity of `π` and `π_Y` and the quasi-projectivity of `Y` are part of
`BCHM.RationalMap.IsWeakLogCanonicalModel`. The quasi-compactness of `Y`, a consequence of its
quasi-projectivity, is an instance argument, since `BCHM.RationalMap.IsSemiampleModel` is stated
under it. The divisor `K_X + Δ` is `Divisor.toRDivisor K + Δ` for the canonical divisor
`K` of `X` (of dimension `n`) carried by the klt hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.9.3][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

private theorem transformDivisor_mapCoeffs_aux {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux _ φ D

private theorem isSeparated_terminal_aux {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    [IsSeparated sX] : IsSeparated (X ↘ ⊤_ Scheme) := by
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- **Weak log canonical models are semiample models** (BCHM, Lemma 3.9.3). Let `π : X ⟶ U` be a
morphism of normal projective varieties over `ℂ`, `K` a canonical divisor of `X` of dimension
`n`, and `(X, Δ)` a klt pair with `Δ` big over `U`. If `φ : X ⤏ Y` is a weak log canonical model
of `K + Δ` over `U`, with `π_Y : Y ⟶ U` a morphism over `ℂ`, then `φ` is a semiample model of
`K + Δ` over `U`. -/
@[mmp "lem_bcv_weak_i"]
public theorem IsWeakLogCanonicalModel.isSemiampleModel {X Y U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hXp : Mori.IsProjectiveVariety ℂ sX) (hUn : IsNormalVariety ℂ sU)
    (hUp : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {φ : X.RationalMap Y} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hΔ : IsKawamataLogTerminal sX n K Δ) (hΔb : Δ.IsBigOver π)
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) :
    IsSemiampleModel sX sY π πY φ (Divisor.toRDivisor K + Δ) := by
  classical
  have hYv : Mori.IsVariety ℂ sY := hφ.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  have hYnv : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  have hXnv : IsNormalVariety ℂ sX := hΔ.1.isNormalVariety
  haveI : IsNormal U := hUn.2
  have hUv : Mori.IsVariety ℂ sU := hUp.toIsVariety
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := ⟨isSeparated_terminal_aux sU⟩
  have hnp := hφ.isNonPositive
  have hbc := hnp.isBirationalContractionOver
  have hYproj : Mori.IsProjectiveVariety ℂ sY :=
    IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective_target hπY
  have hkltY := hnp.isKawamataLogTerminal_transformDivisor hΔ hYnv
  have hbigY := hbc.isBigOver_transformDivisor hXnv hYnv hΔb
  have hMR : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ := by
    rw [map_add, transformDivisor_toRDivisor_aux]
  have hnef : IsRelativelyNef ℂ sY πY (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ) := by
    rw [← hMR]
    exact hφ.isRelativelyNef
  have hsemi := IsKawamataLogTerminal.isSemiampleOver_of_isBigOver hYproj hUp hπY hkltY
    hbigY hnef
  exact ⟨hYnv, hnp, by rw [hMR]; exact hsemi⟩

end MMP.BCHM.RationalMap
