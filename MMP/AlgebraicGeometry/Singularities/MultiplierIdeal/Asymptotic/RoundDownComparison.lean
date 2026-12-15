module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.IndependentOfResolution
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Singularities.Semismooth.Normalization
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.LinEquiv
public import MMP.AlgebraicGeometry.Singularities.LogResolution.MoriComparison
public import MMP.AlgebraicGeometry.Dimension.LocallyOfFiniteType

/-!
# Comparing multiplier ideals through round-downs of pullbacks to a log resolution

Let `X` be a non-singular variety over a field `k` of characteristic zero, `D` and `D'`
`ℝ`-divisors on `X` and `μ : X' ⟶ X` a log resolution of both `D` and `D'`. If
`coeff_E ⌊μ^*D⌋ ≤ coeff_E ⌊μ^*D'⌋` for every prime divisor `E ⊆ X'`, then
`𝒥(X, D') ⊆ 𝒥(X, D)`: both multiplier ideals may be computed on `μ`, and
`μ_*𝒪_{X'}(K_{X'/X} - ⌊μ^*D'⌋) ⊆ μ_*𝒪_{X'}(K_{X'/X} - ⌊μ^*D⌋)`.

## Main results

* `IsMultiplierIdeal.subset_of_coeff_roundDown_le`: the inclusion `𝒥(X, D') ⊆ 𝒥(X, D)`.

## Implementation notes

* A multiplier ideal is a family of subsets of `K(X)`, one for each open of `X`, satisfying
  `IsMultiplierIdeal`. The inclusion `𝒥(X, D') ⊆ 𝒥(X, D)` is the inclusion of these subsets over
  every open, for any multiplier ideals of `D'` and of `D`, each computed on any log resolution.
* The pullbacks `μ^*D` and `μ^*D'` are given by Weil `ℝ`-divisors on `X'` satisfying
  `IsWeilPullback`, and `⌊·⌋` is `WeilRDivisor.roundDown`.
* The base field is any field `k` of characteristic zero rather than `ℂ`; over such a field
  multiplier ideals do not depend on the log resolution.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry II*, Springer, 2004, §9.2 and §11.1.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Intersection

open MMP.Mori (Divisor RDivisor)

/-- The relative canonical divisor `K_{X'/X}` of a birational morphism of non-singular
varieties exists. -/
private theorem exists_isRelativeCanonicalDivisor_floor {k : Type u} [Field k] {X V : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral V] [MMP.Mori.IsVariety k sX]
    (hX : MMP.Mori.IsSmoothScheme sX) {g : V ⟶ X} [MMP.Mori.IsVariety k (g ≫ sX)]
    (hV : MMP.Mori.IsSmoothScheme (g ≫ sX)) (hg : MMP.Mori.IsBirationalMorphism g) :
    ∃ K : V.CartierDivisor, IsRelativeCanonicalDivisor sX g K := by
  haveI : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (g ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation sX :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : LocallyOfFinitePresentation (g ≫ sX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : Smooth sX := (MMP.Mori.isSmoothScheme_iff _).mp hX
  haveI : Smooth (g ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hV
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  haveI : QuasiCompact (g ≫ sX) := AlgebraicGeometry.IsVariety.toQuasiCompact
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (g ≫ sX)
  obtain ⟨n, hn⟩ :=
    exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType (g ≫ sX)
  have hdX : topologicalKrullDim X = topologicalKrullDim V :=
    topologicalKrullDim_eq_of_isBirationalMorphism sX (g ≫ sX) hg
  have := smoothOfRelativeDimension_of_isVariety sX n (hdX.trans hn)
  have := smoothOfRelativeDimension_of_isVariety (g ≫ sX) n hn
  have hiX := Stacks.Discriminant.isInvertible_relativeDifferentialForms sX n
  haveI : Stacks.Ample.IsInvertibleModule V (Scheme.Hom.relativeDifferentialForms (g ≫ sX) n) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (g ≫ sX) n
  haveI : Stacks.Ample.IsInvertibleModule V ((Scheme.Modules.pullback g).obj
      (Scheme.Hom.relativeDifferentialForms sX n)) :=
    @Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback _ _
      g.toLRSHom.toShHom _ hiX
  have hreg := isRegularHom_jacobianSection sX hg n
  obtain ⟨K, hK⟩ := hreg.exists_isDivisorOfHom
  exact ⟨K, n, hn, Or.inl ⟨hreg, hK⟩⟩

/-- The sections of `μ_*𝒪_{X'}(G)` grow with `G`. -/
private theorem multiplierIdealSections_mono_floor {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] (μ : X' ⟶ X) [IsDominant μ]
    {G G' : Divisor X'} (h : ∀ P, G.coeff P ≤ G'.coeff P) (U : X.Opens) :
    multiplierIdealSections μ G U ⊆ multiplierIdealSections μ G' U := by
  rintro g ⟨h0, hg⟩
  exact ⟨h0, fun P hP => (hg P hP).trans (WithZero.exp_le_exp.mpr (h P))⟩

/-- **Comparing multiplier ideals on a common log resolution** (Lazarsfeld §11.1): on a
non-singular variety `X` over a field of characteristic zero, let `μ : X' ⟶ X` be a log resolution
of the `ℝ`-divisors `D` and `D'`, with `μ^*D` and `μ^*D'` having Weil `ℝ`-divisors `F` and `F'`.
If `coeff_E ⌊F⌋ ≤ coeff_E ⌊F'⌋` for every prime divisor `E` of `X'`, then every multiplier ideal
`J' = 𝒥(X, D')` is contained in every multiplier ideal `J = 𝒥(X, D)`, over every open of `X`. -/
@[mmp "lem_ami_asymptotic_directed_floor_compare"]
public theorem IsMultiplierIdeal.subset_of_coeff_roundDown_le {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}
    (hX : MMP.Mori.IsVariety k sX) (hXs : MMP.Mori.IsSmoothScheme sX)
    {D D' : RCartierDivisor X} {X' : Scheme.{u}} {μ : X' ⟶ X}
    (hμ : IsLogResolution sX D μ) (hμ' : IsLogResolution sX D' μ)
    {F F' : RDivisor X'} (hF : IsWeilPullback μ D F) (hF' : IsWeilPullback μ D' F')
    (hFF' : ∀ E : MMP.Mori.PrimeDivisor X',
      (WeilRDivisor.roundDown F).coeff E ≤ (WeilRDivisor.roundDown F').coeff E)
    {J J' : X.Opens → Set X.functionField}
    (hJ : IsMultiplierIdeal sX D J) (hJ' : IsMultiplierIdeal sX D' J') (U : X.Opens) :
    J' U ⊆ J U := by
  classical
  haveI := hX
  obtain ⟨-, hb, hv, hs, -⟩ := id hμ
  haveI : MMP.Mori.IsVariety k (μ ≫ sX) := hv
  haveI : IsIntegral X' := AlgebraicGeometry.IsVariety.toIsIntegral (f := μ ≫ sX)
  haveI : LocallyOfFiniteType (μ ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : QuasiCompact (μ ≫ sX) := AlgebraicGeometry.IsVariety.toQuasiCompact
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ sX)
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  haveI : IsNoetherian X' := ⟨⟩
  haveI : Smooth (μ ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hs
  haveI : IsNormal X' := isNormal_of_smooth_over_field (μ ≫ sX)
  haveI : IsDominant μ := hb.isDominant
  obtain ⟨K, hK⟩ := exists_isRelativeCanonicalDivisor_floor hXs hs hb
  obtain ⟨wK, hwK⟩ := exists_isWeilDivisorOfCartier K
  have hJD : IsMultiplierIdealOn sX D μ
      (multiplierIdealSections μ (wK - WeilRDivisor.roundDown F)) :=
    ⟨hμ, inferInstance, inferInstance, inferInstance, inferInstance, K, wK, F, hK, hwK, hF, rfl⟩
  have hJD' : IsMultiplierIdealOn sX D' μ
      (multiplierIdealSections μ (wK - WeilRDivisor.roundDown F')) :=
    ⟨hμ', inferInstance, inferInstance, inferInstance, inferInstance, K, wK, F', hK, hwK, hF',
      rfl⟩
  obtain ⟨X₁, μ₁, hJ₁⟩ := hJ
  obtain ⟨X₂, μ₂, hJ₂⟩ := hJ'
  obtain rfl := IsMultiplierIdealOn.unique hX hXs hJ₁ hJD
  obtain rfl := IsMultiplierIdealOn.unique hX hXs hJ₂ hJD'
  refine multiplierIdealSections_mono_floor μ (fun P => ?_) U
  have e : ∀ F : RDivisor X', (wK - WeilRDivisor.roundDown F).coeff P =
      wK.coeff P - ⌊F.coeff P⌋ := fun F => by
    rw [MMP.Mori.DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply,
      ← MMP.Mori.DivisorWithCoeffs.coeff_apply, ← MMP.Mori.DivisorWithCoeffs.coeff_apply,
      WeilRDivisor.coeff_roundDown]
  have h := hFF' P
  rw [WeilRDivisor.coeff_roundDown, WeilRDivisor.coeff_roundDown] at h
  rw [e, e]
  omega

end MMP.Intersection
