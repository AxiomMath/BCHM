module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.MMP.Contraction.DivisorialContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.MMP.Contraction.ExtremalRayContraction
public import MMP.AlgebraicGeometry.MMP.Flip.FlippingContraction
public import MMP.AlgebraicGeometry.MMP.Contraction.MoriFibreSpace
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.ScalingNumberExtremalRay
public import MMP.AlgebraicGeometry.MMP.Contraction.RealRayContraction
public import MMP.AlgebraicGeometry.MMP.Contraction.RelativeContractionOfRay
public import MMP.AlgebraicGeometry.MMP.Contraction.RayContractionExtremal
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.Dlt.DltLogCanonical
public import MMP.AlgebraicGeometry.Singularities.Dlt.QFactorialKltPerturbation
public import MMP.AlgebraicGeometry.ProjectiveSpace.GraphEmbedding
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.ExtremalContractionTrichotomy

/-!
# A step of the minimal model program with scaling from a dlt pair

Let `π : X ⟶ U` be a morphism of normal projective complex varieties with `X` `ℚ`-factorial. Let
`(X, Δ = A + B)` be a divisorially log terminal pair with `A ≥ 0` big over `U` and `B ≥ 0`, such
that the augmented base locus `𝐁₊(A/U)` contains no non-klt centre of `(X, Δ)`, and let `C`
be an `ℝ`-divisor such that `K_X + Δ` is not nef over `U` while `K_X + Δ + C` is nef over `U`.
Then there are a real number `0 < λ ≤ 1`, a `(K_X + Δ)`-negative extremal ray `R` of
`NE̅(X/U)` and a contraction `f : X ⟶ Z` of `R` such that `K_X + Δ + λ C` is nef over `U` and
zero on `R`, `K_X + Δ + t C` is not nef over `U` for every `0 ≤ t < λ`, and `f` is a Mori fibre
space, a divisorial contraction or a flipping contraction of `(X, Δ)`.

The pair `(X, Δ)` is log canonical and `(X, Δ - ⌊Δ⌋)` is Kawamata log terminal, so the scaling
number `λ` and the ray `R` exist, and the cone theorem contracts `R`. The contraction has
relative Picard number one with `-(K_X + Δ)` relatively ample; it is a Mori fibre space if it
lowers the dimension, a flipping contraction if it is small, and a divisorial contraction
otherwise.

## Main results

* `IsDivisoriallyLogTerminal.exists_isContractionOfExtremalRay_isRelativelyNef_add_smul`

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`: `X` and `U` are projective varieties, `U` is
normal, `X` is normal and `ℚ`-factorial, and `π` is a morphism over `ℂ`. Projectivity of `X`
is equivalent, for `U` projective, to projectivity of `π`. The canonical divisor `K` of `X`, of
dimension `n`, is an explicit argument; the Mori fibre space, divisorial and flipping
contractions are taken with this `K`. "`𝐁₊(A/U)` contains no non-klt centre" says that no `Z`
with `IsNonKltCentre sX (A + B) Z` is a subset of `𝐁₊(A/U)`.

[BCHM] takes `C ≥ 0`; the argument does not use it, so `C` is an arbitrary `ℝ`-divisor here. It
is `ℝ`-Cartier because `X` is `ℚ`-factorial.

The value `D · u` of an `ℝ`-Cartier divisor `D` on a class `u ∈ N₁(X/U)` is computed from a
presentation `D = ∑ⱼ rⱼ Lⱼ` by Cartier divisors as `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ)`, which does not depend
on the presentation. The conclusion provides one presentation of `K + Δ` that is negative on the
nonzero classes of `R`, and one presentation of `K + Δ + λ C` that vanishes on `R`. That `R` is
an extremal ray of `NE̅(X/U)` is part of `IsContractionOfExtremalRay`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §5][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A dominant morphism of integral varieties over `ℂ` does not raise dimension in the target. -/
private theorem topologicalKrullDim_le_of_isDominant_aux {A B : Scheme.{0}}
    [IsIntegral A] [IsIntegral B] {sA : A ⟶ Spec (.of ℂ)} {sB : B ⟶ Spec (.of ℂ)}
    [LocallyOfFiniteType sA] [LocallyOfFiniteType sB] (g : A ⟶ B) [IsDominant g]
    (hg : g ≫ sB = sA) : topologicalKrullDim B ≤ topologicalKrullDim A := by
  subst hg
  rw [MMP.Fourfold.topologicalKrullDim_eq_toNat_trdeg sB,
    MMP.Fourfold.topologicalKrullDim_eq_toNat_trdeg (g ≫ sB)]
  letI := functionFieldAlgebra sB
  letI := functionFieldAlgebra (g ≫ sB)
  letI := functionFieldMapAlgebra g
  haveI := isScalarTower_functionFieldMap sB g
  have h := trdeg_le_of_injective
    (IsScalarTower.toAlgHom ℂ B.functionField A.functionField) (RingHom.injective _)
  haveI := essFiniteType_functionField (sX := g ≫ sB)
  have hfin : Algebra.trdeg ℂ A.functionField < Cardinal.aleph0 :=
    trdeg_lt_aleph0 (K := ℂ) (L := A.functionField)
  exact_mod_cast Cardinal.toNat_le_toNat h hfin

/-- **A step of the minimal model program with scaling from a dlt pair**. Let `π : X ⟶ U` be a
morphism over `ℂ` of projective varieties, with `U` normal and `X` normal and `ℚ`-factorial, and
`K` a canonical divisor of `X` of dimension `n`. Let `(X, A + B)` be a dlt pair with `A ≥ 0` big
over `U` and `B ≥ 0`, such that no non-klt centre of `(X, A + B)` is contained in `𝐁₊(A/U)`, and
let `C` be an `ℝ`-divisor with `K + A + B` not nef over `U` and `K + A + B + C` nef over `U`. Then
there are a real number `0 < λ ≤ 1`, an extremal ray `R` of `NE̅(X/U)` on which `K + A + B` is
negative and a contraction `f : X ⟶ Z` of `R` over `U` such that `K + A + B + λ C` is nef over `U`
and zero on `R`, `K + A + B + t C` is not nef over `U` for every `0 ≤ t < λ`, and `f` is a Mori
fibre space, a divisorial contraction or a flipping contraction of `(X, A + B)`. -/
@[mmp "lem_bsl_scaling_step_exists"]
public theorem IsDivisoriallyLogTerminal.exists_isContractionOfExtremalRay_isRelativelyNef_add_smul
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    (hQ : MMP.Fourfold.IsQFactorial sX) {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {A B C : RDivisor X}
    (hΔ : IsDivisoriallyLogTerminal sX (A + B)) (hA : 0 ≤ A) (hAbig : A.IsBigOver π)
    (hB : 0 ≤ B)
    (hZ : ∀ Z : Set X, IsNonKltCentre sX (A + B) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (hnot : ¬ IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B)))
    (hnef : IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + C)) :
    ∃ (l : ℝ) (R : Set (RelativeNumericalCurveClasses sX π)) (Z : Scheme.{0})
      (sZ : Z ⟶ Spec (.of ℂ)) (f : X ⟶ Z) (πZ : Z ⟶ U),
      IsContractionOfExtremalRay ℂ sX sU sZ π R f πZ ∧
      (∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
        Divisor.toRDivisor K + (A + B) = ∑ j, r j • Divisor.toRDivisor (L j) ∧
          ∀ u ∈ R, u ≠ 0 →
            ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
              RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) < 0) ∧
      0 < l ∧ l ≤ 1 ∧
      IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + l • C) ∧
      (∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
        Divisor.toRDivisor K + (A + B) + l • C = ∑ j, r j • Divisor.toRDivisor (L j) ∧
          ∀ u ∈ R,
            ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
              RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → t < l →
        ¬ IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + (A + B) + t • C)) ∧
      (IsMoriFibreSpace sX sZ n K (A + B) f ∨
        IsDivisorialContractionOfPair sX sZ n K (A + B) f ∨
        IsFlippingContraction sX sZ n K (A + B) f) := by
  classical
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  have hKΔc : IsCartierCombination (Divisor.toRDivisor K + (A + B)) :=
    hQ.isCartierCombination _
  have hlc : IsLogCanonical sX n K (A + B) := hΔ.isLogCanonical hK hKΔc
  have hklt : IsKawamataLogTerminal sX n K
      ((A + B) - (1 : ℝ) • Divisor.toRDivisor (DivisorWithCoeffs.roundDown (A + B))) :=
    hΔ.isKawamataLogTerminal_sub_smul_roundDown hQ hK one_pos le_rfl
  obtain ⟨R, l, hR, hneg, hl0, hl1, hnef', hzero, hnot'⟩ :=
    IsLogCanonical.exists_isExtremalRay_isRelativelyNef_add_smul hX hU hπ hlc hA hAbig hB hZ
      hklt hnot hnef
  have hset : IsProjectiveSetting ℂ sX sU π :=
    ⟨inferInstance, inferInstance, hX, hU, hπ⟩
  obtain ⟨Z, ψ, g, hψ⟩ :=
    IsLogCanonical.exists_isRelativeContractionOfFace_of_isExtremalRay hset hlc hklt hR hneg
  have hf := IsContractionOfExtremalRay.of_isRelativeContractionOfFace (sZ := g ≫ sU) hX hU hπ hR
    hψ rfl
  have hnegc := hf.isNegativeExtremalContraction hset hlc hklt hneg
  refine ⟨l, R, Z, g ≫ sU, ψ, g, hf, hneg, hl0, hl1, hnef', hzero, hnot', ?_⟩
  have hcontr := hnegc.isContraction
  have hρ := hnegc.relativePicardNumber_eq_one
  have hample : IsRelativelyAntiAmple ψ (Divisor.toRDivisor K + (A + B)) :=
    hnegc.isRelativelyAntiAmple
  have hZnv := hf.isNormalVariety_target
  have hψs : ψ ≫ (g ≫ sU) = sX := by rw [← Category.assoc, hf.comp_eq, hπ]
  by_cases hlt : topologicalKrullDim Z < topologicalKrullDim X
  · exact Or.inl ⟨hlc, hZnv, hf.isGrothendieckProjective, hQ, hcontr, hρ, hlt, hample⟩
  haveI : IsIntegral Z := hcontr.isVariety_target.toIsIntegral
  haveI : LocallyOfFiniteType (g ≫ sU) := hcontr.isVariety_target.toLocallyOfFiniteType
  haveI : IsProper ψ := hcontr.isProper
  haveI : Surjective ψ := Scheme.Hom.surjective_of_isIso_app ψ hcontr.isIso_app
  haveI : IsDominant ψ := ⟨(Surjective.surj (f := ψ)).denseRange⟩
  have hbir : IsBirationalContraction ℂ (g ≫ sU) sX ψ :=
    ⟨hcontr, le_antisymm (not_lt.1 hlt) (topologicalKrullDim_le_of_isDominant_aux ψ hψs)⟩
  by_cases hs : IsSmall ℂ (g ≫ sU) sX ψ
  · exact Or.inr (Or.inr ⟨hlc, hQ, hZnv, hf.isGrothendieckProjective, hs, hρ, hample⟩)
  · have hZp : Mori.IsProjectiveVariety ℂ (g ≫ sU) :=
      IsProjectiveVariety.of_isProjective hU hf.isGrothendieckProjective_target rfl
    have hψp : AlgebraicGeometry.IsProjectiveMorphism ψ :=
      isProjectiveMorphism_of_isProjectiveVariety hX hZp ψ hψs
    exact Or.inr (Or.inl ⟨hlc, hZnv, hf.isGrothendieckProjective, hQ, hbir, hρ,
      exists_primeDivisor_exceptionalSet_eq_support_of_not_isSmall sX (g ≫ sU) hQ hZnv ψ hbir
        hψp hρ hs, hample⟩)

end MMP.BCHM
