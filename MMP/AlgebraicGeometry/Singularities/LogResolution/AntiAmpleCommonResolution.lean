module
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleOverResolution
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverQuasiProjective
public import MMP.AlgebraicGeometry.Morphisms.Birational.InverseCompHom
public import MMP.AlgebraicGeometry.Resolution.StrongResolution.QuasiProjective

/-!
# A smooth common resolution with an anti-ample exceptional divisor

Let `π : X ⟶ U` and `πY : Y ⟶ U` be projective morphisms of normal varieties over `ℂ`, with `U`
quasi-projective, and let `φ : X ⤏ Y` be a birational map over `U`. The map `φ` admits a common
resolution `p : W ⟶ X`, `q : W ⟶ Y` with `W` smooth, and an effective Cartier divisor `F` on `W`
with every component exceptional over `Y` and `-F` relatively ample for `q`.

## Main results

* `exists_isCommonResolution_isRelativelyAmpleCartier_neg`: a smooth common resolution `(W, p, q)`
  of `φ` and an effective Cartier divisor `F` on `W`, with every component exceptional over `Y` and
  `-F` relatively ample for `q`.

## Implementation notes

The varieties `X`, `Y` and `U` carry structure morphisms `sX`, `sY`, `sU` to `Spec ℂ`, and `π`,
`πY` are morphisms over `ℂ`: `π ≫ sU = sX` and `πY ≫ sU = sY`. The map `φ` lies over `U` in the
sense of `Flips.RationalMap.IsOver π πY φ`, the equality `πY ∘ φ = π` of rational maps.

A component of `F` is a prime divisor `G` with `F.coeff G ≠ 0`, and exceptionality of `G` over `Y`
is `Flips.IsExceptionalPrimeDivisor sY q G`. Relative ampleness of `-F` for `q` is
`Flips.IsRelativelyAmpleCartier q (-F)`, defined for a locally Noetherian, normal and quasi-compact
source, so `IsLocallyNoetherian W`, `IsNormal W` and `CompactSpace W` are existentially quantified
together with `W`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RationalMap.IsBirational

open MMP.Mori MMP.Flips

/-- **A smooth common resolution with an anti-ample exceptional divisor.** Let `π : X ⟶ U` and
`πY : Y ⟶ U` be projective morphisms of normal varieties over `ℂ`, with `U` quasi-projective, and
`φ : X ⤏ Y` a birational map over `U`. The map `φ` admits a common resolution `(W, p, q)` with `W`
smooth and an effective Cartier divisor `F` on `W` with every component exceptional over `Y` and
`-F` relatively ample for `q`. -/
@[mmp "lem_bpr_antiample_exceptional_resolution"]
public theorem exists_isCommonResolution_isRelativelyAmpleCartier_neg
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (sU : U ⟶ Spec (.of ℂ)) [IsQuasiProjectiveVariety ℂ sU]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : IsGrothendieckProjective π)
    (hπY : IsGrothendieckProjective πY) (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : RationalMap.IsBirational φ)
    (hφU : Flips.RationalMap.IsOver π πY φ) :
    ∃ (W : Scheme.{0}) (p : W ⟶ X) (q : W ⟶ Y), IsCommonResolution sX sY φ p q ∧
      IsSmoothScheme (p ≫ sX) ∧
      ∃ (_ : IsLocallyNoetherian W) (_ : IsNormal W) (_ : CompactSpace W) (F : Divisor W),
        F.IsEffective ∧ F.IsCartier ∧
        (∀ G : Mori.PrimeDivisor W, F.coeff G ≠ 0 → IsExceptionalPrimeDivisor sY q G) ∧
        IsRelativelyAmpleCartier q (-F) := by
  classical
  have hXv : IsVariety ℂ sX := hX.1
  have hYv : IsVariety ℂ sY := hY.1
  haveI hXn : IsNormal X := hX.2
  haveI hYn : IsNormal Y := hY.2
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsIntegral Y := hYv.toIsIntegral
  have hXq : IsQuasiProjectiveVariety ℂ sX :=
    IsQuasiProjectiveVariety.of_isGrothendieckProjective inferInstance hπ hπs
  have hYq : IsQuasiProjectiveVariety ℂ sY :=
    IsQuasiProjectiveVariety.of_isGrothendieckProjective inferInstance hπY hπYs
  have hAmpleX : HasAmpleInvertibleSheaf X := hXq.hasAmpleInvertibleSheaf
  have hAmpleY : HasAmpleInvertibleSheaf Y := hYq.hasAmpleInvertibleSheaf
  haveI : IsProper π := hπ.isProper
  haveI : IsProper πY := hπY.isProper
  obtain ⟨Z, g₁, g₂, hZ, hg₁p, hg₂p, hg₁b, hg₂b, ⟨φ', hφ', hrel⟩, hcomm⟩ :=
    MMP.Mori.exists_isNormalVariety_isProper_isBirationalMorphism hX hY π πY φ hφ hφU
  haveI := hg₁p
  haveI := hg₂p
  haveI : IsIntegral Z := hZ.1.toIsIntegral
  haveI : IsNormal Z := hZ.2
  haveI : LocallyOfFiniteType (g₁ ≫ sX) := hZ.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (g₁ ≫ sX)
  have hZs : g₁ ≫ sX = g₂ ≫ sY := by
    rw [← hπs, ← hπYs, ← Category.assoc, hcomm, Category.assoc]
  have hZ' : IsNormalVariety ℂ (g₂ ≫ sY) := hZs ▸ hZ
  haveI : AlgebraicGeometry.IsVariety ℂ sY := hYv
  obtain ⟨W₀, w, hW₀, hwb, g', hW₀s, hwP, hg', -, -⟩ :=
    MMP.Resolution.exists_isSmoothScheme_isProjectiveMorphism_forall_valuation_eq (k := ℂ) sY
      (ι := Unit) (X := fun _ => Z) (fun _ => g₂) (fun _ => hg₂b) (fun _ => hZ')
      (κ := Empty) (fun j => nomatch j) (fun j => nomatch j)
  obtain ⟨hgw, hgP, hgb⟩ := hg' ()
  set g := g' ()
  have hwP' : IsProjective w :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf w hAmpleY).2 hwP
  obtain ⟨W, r, hWqp, hWsm, hrP, hrB, hLN, hN, hC, D, hD0, hDc, hDexc, hDamp⟩ :=
    MMP.Mori.exists_isRelativelyAmpleCartier_neg_of_isExceptionalPrimeDivisor hYq hW₀.1 hW₀s hwP'
      hwb
  haveI := hLN
  haveI := hN
  haveI := hC
  haveI := hWqp
  have hWv : IsVariety ℂ (r ≫ w ≫ sY) := ((isQuasiProjectiveVariety_iff ℂ _).1 hWqp).1
  have hpq : ((r ≫ g) ≫ g₁) ≫ sX = r ≫ w ≫ sY := by
    rw [Category.assoc, Category.assoc, hZs, ← Category.assoc g, hgw]
  have hqq : (r ≫ g) ≫ g₂ = r ≫ w := by rw [Category.assoc, hgw]
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : IsIntegral W₀ := hW₀.1.toIsIntegral
  haveI : IsNormal W₀ := hW₀.2
  haveI : LocallyOfFiniteType (w ≫ sY) := hW₀.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W₀ := LocallyOfFiniteType.isLocallyNoetherian (w ≫ sY)
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsNoetherian Y := ⟨⟩
  haveI : IsProper r := hrP.isProper
  haveI : IsProper g := isProper_of_isProjectiveMorphism g hgP
  haveI : IsProper w := hwP'.isProper
  have hgb' : AlgebraicGeometry.IsBirational g :=
    MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hgb
  have hrb' : AlgebraicGeometry.IsBirational r :=
    MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hrB
  have hwb' : AlgebraicGeometry.IsBirational w :=
    MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hwb
  have hg₁b' : AlgebraicGeometry.IsBirational g₁ :=
    MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hg₁b
  have hgg₁ : IsBirationalMorphism (g ≫ g₁) :=
    MMP.Mori.isBirationalMorphism_comp_of_isBirational g₁ g hg₁b' hgb'
  have hpb : IsBirationalMorphism ((r ≫ g) ≫ g₁) := by
    rw [Category.assoc]
    exact MMP.Mori.isBirationalMorphism_comp_of_isBirational (g ≫ g₁) r
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hgg₁) hrb'
  have hqb : IsBirationalMorphism (r ≫ w) :=
    MMP.Mori.isBirationalMorphism_comp_of_isBirational w r hwb' hrb'
  haveI : IsVariety ℂ sX := hXv
  haveI : IsProper ((r ≫ g) ≫ g₁) := inferInstance
  have hpm : IsProjectiveMorphism ((r ≫ g) ≫ g₁) :=
    MMP.isProjectiveMorphism_of_isProper_of_isQuasiProjectiveVariety (r ≫ w ≫ sY) sX _ hpq
  have hpP : IsProjective ((r ≫ g) ≫ g₁) :=
    (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf _ hAmpleX).2 hpm
  have hqP : IsProjective (r ≫ w) := MMP.isProjective_comp hrP hwP'
  have H := preimage_ι_comp_eq_morphismRestrict_comp_precomp (r ≫ g) hrel
  rw [hqq] at H
  obtain ⟨h, hinv, hcomp⟩ := hpb.exists_isInverse_compHom H
  refine ⟨W, (r ≫ g) ≫ g₁, r ≫ w, ⟨?_, hpP, hpb, hqP, hqb, hpq.symm, h, hinv,
    hcomp.trans hφ'⟩, hpq ▸ hWsm, hLN, hN, hC, D, ?_, hDc, hDexc, hDamp⟩
  · rw [hpq]
    exact ⟨hWv, hN⟩
  · intro E
    have := hD0 E
    simpa [DivisorWithCoeffs.coeff_apply] using this

end MMP.Mori.RationalMap.IsBirational
