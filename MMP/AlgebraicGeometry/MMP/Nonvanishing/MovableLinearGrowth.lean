module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.HyperplaneDegree
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Curves.Maps.Derivations
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.MovableNoDivisorialZeros
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.NadelTwist
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.RoundDownAmpleTwist
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.TwistedIdealSheaf
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.RestrictionAwayFromCosupport
public import MMP.AlgebraicGeometry.Curves.RiemannRochInequality
public import MMP.AlgebraicGeometry.CompleteIntersection.CurveHyperplaneDegree
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.RoundDownDegreeGrowth
public import MMP.AlgebraicGeometry.CompleteIntersection.VeryGeneralExists
public import MMP.AlgebraicGeometry.CompleteIntersection.SectionsBound
public import MMP.AlgebraicGeometry.Positivity.AmpleHyperplaneDivisor
import all MMP.AlgebraicGeometry.Divisor.DivisorialSheafCoherent
import all MMP.AlgebraicGeometry.Vanishing.NadelRealDivisor
import all MMP.AlgebraicGeometry.Vanishing.NadelAsymptotic
import all MMP.AlgebraicGeometry.MMP.Nonvanishing.NadelTwist
import all MMP.AlgebraicGeometry.Singularities.PltFloorNormalProjective

/-!
# Linear growth of sections for a movable divisor of positive degree

Let `X` be a smooth projective variety of dimension `n` over `ℂ`, `ι : X ⟶ ℙᴺ_ℂ` a closed
immersion over `ℂ` and `H` a divisor with `𝒪_X(H) ≅ ι^* 𝒪(1)`. Let `D` be a pseudo-effective
`ℝ`-divisor with `N_σ(D) = 0` and `deg_H(D) = (D · H^{n-1}) > 0`. Then there are a divisor `A₀`
and a real number `c₀` with `h⁰(X, 𝒪_X(⌊mD⌋ + A₀)) ≥ m deg_H(D) + c₀` for every integer `m ≥ 1`.

With `c` absorbing the fractional parts of `mD` (`cH - {mD}` ample), `A₀ = K_X + (c + n)H` and
`𝒥_m = 𝒥(‖mD + H‖)`, Nadel vanishing kills the higher cohomology of
`𝒥_m ⊗ 𝒪_X(K_X + ⌊mD⌋ + (c + n)H - tH)` for `0 ≤ t ≤ n - 1`. The cosupport of `𝒥_m` has no
divisorial components because `N_σ(D) = 0`, so a very general complete intersection curve `C` of
`n - 1` hyperplane sections misses all of them; restricting to `C` bounds `h⁰` from below by
`h⁰(C, 𝒪_X(⌊mD⌋ + A₀)|_C)`, and Riemann–Roch on `C` gives the linear bound.

## Main results

* `IsSigmaNegativePart.exists_mul_hyperplaneDegree_add_le_h0_roundDown`: the linear lower bound
  `m deg_H(D) + c₀ ≤ h⁰(X, 𝒪_X(⌊mD⌋ + A₀))` for `m ≥ 1`.

## Implementation notes

The hypothesis `N_σ(D) = 0` is `IsSigmaNegativePart sX D 0`, which contains pseudo-effectivity of
`D` and projectivity of `X`. Projective space `ℙᴺ_ℂ` and `𝒪(1)` are
`Intersection.ProjSpace ℂ (ULift (Fin (N + 1)))` and `Intersection.ProjSpace.twistOne`, as in
`Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne`, which produces
such `ι` and `H`. The closed immersion is kept, rather than only ampleness of `H`, because the
complete intersection curve is cut out by sections of `𝒪_X(H)` coming from linear forms on `ℙᴺ`.
Properness of `sX` and the instances `IsLocallyNoetherian X`, `IsNormal X`, `CompactSpace X`
follow from the other hypotheses and are assumed because `hyperplaneDegree` is defined under them.
The dimension `n` of `X` is exact, `topologicalKrullDim X = n`. No hypothesis `n ≥ 1` is imposed:
for `n = 0` there are no prime divisors, so `D = 0` and `deg_H(D) = 0`. The round-down `⌊mD⌋` is
`Mori.DivisorWithCoeffs.roundDown` of `(m : ℝ) • D`, and `h⁰` is `Mori.Divisor.h0`.

The ideal sheaf `𝒥_m ⊆ 𝒪_X` of the asymptotic multiplier ideal is an ideal sheaf of a closed
subscheme (`AlgebraicGeometry.Scheme.IdealSheafData`) whose ideals on affine opens are the sections
of `μ_*𝒪_Y(G)` for a log resolution `μ : Y ⟶ X`. The two are identified as `𝒪_X`-modules by
pulling back regular functions to `Y` (an isomorphism, since it is bijective on every affine
open), which transfers Nadel vanishing for `μ_*𝒪_Y(G + μ^*(K_X + M))` to
`𝒥_m ⊗ 𝒪_X(K_X + M)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], V.1.12
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace MMP.Mori.RDivisor

open MMP.Intersection MMP.Fourfold.CurveMapDerivations

section Bridge

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (μ : Y ⟶ X) [IsDominant μ]

private theorem functionFieldMap_germToFunctionField_aux (V : X.Opens) [Nonempty V]
    [Nonempty (μ ⁻¹ᵁ V)] (s : Γ(X, V)) :
    functionFieldMap μ (X.germToFunctionField V s) =
      Y.germToFunctionField (μ ⁻¹ᵁ V) (μ.app V s) := by
  simp only [functionFieldMap, Scheme.germToFunctionField, TopCat.Presheaf.stalkCongr_hom,
    Scheme.Hom.appLE, ← ConcreteCategory.comp_apply, Category.assoc,
    TopCat.Presheaf.germ_res]
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]

/-- The rational-function section of the pullback of a regular function. -/
private noncomputable def pullSec (V : X.Opens) (a : Γ(X, V)) :
    ToType ((rationalFunctionsPresheaf Y).obj (op (μ ⁻¹ᵁ V))) :=
  (toRationalFunctionsPresheaf Y).app (op (μ ⁻¹ᵁ V)) (μ.app V a)

private theorem evFF_pullSec (V : X.Opens) (a : Γ(X, V))
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ μ ⁻¹ᵁ V}) :
    haveI : Nonempty (μ ⁻¹ᵁ V) := ⟨⟨_, Z.2⟩⟩
    haveI : Nonempty V := ⟨⟨μ (componentGenericPoint Y Z.1), Z.2⟩⟩
    evFF (pullSec μ V a) Z = functionFieldMap μ (X.germToFunctionField V a) := by
  haveI : Nonempty (μ ⁻¹ᵁ V) := ⟨⟨_, Z.2⟩⟩
  haveI : Nonempty V := ⟨⟨μ (componentGenericPoint Y Z.1), Z.2⟩⟩
  rw [functionFieldMap_germToFunctionField_aux]
  unfold evFF pullSec
  rw [toRationalFunctionsPresheaf_app_apply]
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]

private theorem pullSec_add (V : X.Opens) (a b : Γ(X, V)) :
    pullSec μ V (a + b) = pullSec μ V a + pullSec μ V b := by
  unfold pullSec; simp

private theorem pullSec_zero (V : X.Opens) : pullSec μ V (0 : Γ(X, V)) = 0 := by
  unfold pullSec; simp

private theorem pullSec_map {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) :
    pullSec μ W (X.presheaf.map (homOfLE h).op a) =
      (rationalFunctionsPresheaf Y).map (homOfLE (μ.preimage_mono h)).op (pullSec μ V a) := by
  unfold pullSec
  have h1 : μ.app W (X.presheaf.map (homOfLE h).op a) =
      Y.presheaf.map (homOfLE (μ.preimage_mono h)).op (μ.app V a) := by simp
  rw [h1]
  exact (ConcreteCategory.congr_hom
    ((toRationalFunctionsPresheaf Y).naturality (homOfLE (μ.preimage_mono h)).op) (μ.app V a))

private theorem pullSec_mul (V : X.Opens) (r a : Γ(X, V)) :
    pullSec μ V (r * a) = (toRationalFunctionsPresheaf Y).app (op (μ ⁻¹ᵁ V)) (μ.app V r) *
      pullSec μ V a := by
  unfold pullSec; simp

variable [IsLocallyNoetherian Y] [IsNormal Y] (G : Divisor Y) (I : X.IdealSheafData)

/-- The hypothesis that the ideal `I` has, on every non-empty affine open, the sections of
`μ_*𝒪_Y(G)`. -/
private def IsIdealOf : Prop :=
  ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
    MMP.Intersection.multiplierIdealSections μ G U =
      X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U))

private theorem germ_mem_multiplierIdealSections (hI : IsIdealOf μ G I) (V : X.Opens)
    [Nonempty V] (a : Γ(X, V))
    (ha : ∃ y, idealSheafSectionsIncl I.subschemeι V y = a) :
    X.germToFunctionField V a ∈ MMP.Intersection.multiplierIdealSections μ G V := by
  refine ⟨fun h => ?_, fun P ⟨x, hxP, hxV⟩ => ?_⟩
  · exfalso
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨_, hx', x', rfl⟩ := μ.denseRange.inter_open_nonempty _ V.isOpen ⟨v.1, v.2⟩
    have : x' ∈ (μ ⁻¹ᵁ V : Y.Opens) := hx'
    rw [h] at this
    exact this
  · obtain ⟨W, hW, hxW, hWV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1
      X.isBasis_affineOpens) (show μ x ∈ V from hxV)
    haveI : Nonempty W := ⟨⟨μ x, hxW⟩⟩
    obtain ⟨y, rfl⟩ := ha
    have hres : ∃ y', idealSheafSectionsIncl I.subschemeι W y' =
        X.presheaf.map (homOfLE hWV).op (idealSheafSectionsIncl I.subschemeι V y) :=
      ⟨(idealSheafModule I.subschemeι).presheaf.map (homOfLE hWV).op y,
        idealSheafSectionsIncl_res _ hWV y⟩
    have hmem := (exists_idealSheafSectionsIncl_eq_iff I hW _).1 hres
    have h1 := hI ⟨W, hW⟩
    have h2 : X.germToFunctionField W (X.presheaf.map (homOfLE hWV).op
        (idealSheafSectionsIncl I.subschemeι V y)) ∈
        MMP.Intersection.multiplierIdealSections μ G W := by
      rw [h1]; exact ⟨_, hmem, rfl⟩
    have h3 := h2.2 P ⟨x, hxP, hxW⟩
    rwa [X.presheaf.germ_res_apply (homOfLE hWV)] at h3

private theorem generic_mem_preimage {V : X.Opens} (h : Nonempty (μ ⁻¹ᵁ V)) :
    genericPoint Y ∈ μ ⁻¹ᵁ V := by
  obtain ⟨z⟩ := h
  exact ((genericPoint_spec Y).mem_open_set_iff (μ ⁻¹ᵁ V).isOpen).mpr ⟨z.1, trivial, z.2⟩

private theorem pullSec_mem (hI : IsIdealOf μ G I) (V : X.Opens)
    (y : Γ(idealSheafModule I.subschemeι, V)) :
    pullSec μ V (idealSheafSectionsIncl I.subschemeι V y) ∈ G.divisorialSubmodule (μ ⁻¹ᵁ V) := by
  by_cases hne : Nonempty (μ ⁻¹ᵁ V)
  · have hg := generic_mem_preimage μ hne
    obtain ⟨z⟩ := hne
    haveI : Nonempty V := ⟨⟨μ z.1, z.2⟩⟩
    haveI : Nonempty (μ ⁻¹ᵁ V) := ⟨z⟩
    let Z := topIndex Y hg
    rw [mem_divisorialSubmodule_iff_mem_multiplierIdealSections μ G V _ Z
      (X.germToFunctionField V (idealSheafSectionsIncl I.subschemeι V y))
      (evFF_pullSec μ V _ Z).symm]
    exact germ_mem_multiplierIdealSections μ G I hI V _ ⟨y, rfl⟩
  · rw [Divisor.mem_divisorialSubmodule]
    intro E ⟨x, _, hxV⟩
    exact absurd ⟨⟨x, hxV⟩⟩ hne

/-- The underlying function of `tHom`. -/
private noncomputable def tFun (hI : IsIdealOf μ G I) (V : X.Opens)
    (y : Γ(idealSheafModule I.subschemeι, V)) : G.divisorialSubmodule (μ ⁻¹ᵁ V) :=
  ⟨pullSec μ V (idealSheafSectionsIncl I.subschemeι V y), pullSec_mem μ G I hI V y⟩

/-- The map `ℐ ⟶ μ_*𝒪_Y(G)` pulling back regular functions in the ideal. -/
private noncomputable def tHom (hI : IsIdealOf μ G I) :
    idealSheafModule I.subschemeι ⟶ (Scheme.Modules.pushforward μ).obj G.divisorialSheaf :=
  ⟨PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun y := tFun μ G I hI V.unop y
          map_zero' := Subtype.ext (by
            change pullSec μ V.unop (idealSheafSectionsIncl I.subschemeι V.unop 0) = 0
            rw [map_zero, pullSec_zero])
          map_add' a b := Subtype.ext (by
            change pullSec μ V.unop (idealSheafSectionsIncl I.subschemeι V.unop (a + b)) =
              pullSec μ V.unop (idealSheafSectionsIncl I.subschemeι V.unop a) +
                pullSec μ V.unop (idealSheafSectionsIncl I.subschemeι V.unop b)
            exact (congrArg (pullSec μ V.unop)
              (map_add (idealSheafSectionsIncl I.subschemeι V.unop) a b)).trans
              (pullSec_add μ _ _ _)) }
      naturality V W i := by
        ext y
        refine Subtype.ext ?_
        have hle : W.unop ≤ V.unop := i.unop.le
        exact (congrArg (pullSec μ W.unop) (idealSheafSectionsIncl_res I.subschemeι hle y)).trans
          (pullSec_map μ hle (idealSheafSectionsIncl I.subschemeι V.unop y)) }
    fun V r y => Subtype.ext
      ((congrArg (pullSec μ V.unop)
        ((idealSheafSectionsIncl I.subschemeι V.unop).map_smul r y)).trans
        (pullSec_mul μ _ r _))⟩

private theorem bijective_tFun (hμ : Function.Bijective (functionFieldMap μ))
    (hI : IsIdealOf μ G I) (U : X.affineOpens) : Function.Bijective (tFun μ G I hI U.1) := by
  by_cases hne : Nonempty (U : X.Opens)
  · have hne' : Nonempty (μ ⁻¹ᵁ (U : X.Opens)) := by
      obtain ⟨v⟩ := hne
      obtain ⟨_, hx', x', rfl⟩ := μ.denseRange.inter_open_nonempty _ (U : X.Opens).isOpen
        ⟨v.1, v.2⟩
      exact ⟨⟨x', hx'⟩⟩
    have hg := generic_mem_preimage μ hne'
    let Z := topIndex Y hg
    constructor
    · intro y y' h
      have h1 := congrArg (fun σ => evFF σ.1 Z) h
      simp only [tFun] at h1
      rw [evFF_pullSec, evFF_pullSec] at h1
      exact idealSheafSectionsIncl_injective _ _
        (X.germToFunctionField_injective _ (hμ.1 h1))
    · rintro ⟨σ, hσ⟩
      obtain ⟨g, hg'⟩ := hμ.2 (evFF σ Z)
      have hgm := (mem_divisorialSubmodule_iff_mem_multiplierIdealSections μ G U.1 σ Z g hg').1 hσ
      rw [hI U] at hgm
      obtain ⟨a, ha, hga⟩ := hgm
      obtain ⟨y, hy⟩ := (exists_idealSheafSectionsIncl_eq_iff I U.2 a).2 ha
      refine ⟨y, Subtype.ext (eq_of_evFF_eq fun Z' => ?_)⟩
      obtain rfl := index_eq Z Z'
      change evFF (pullSec μ U.1 (idealSheafSectionsIncl I.subschemeι U.1 y)) Z = evFF σ Z
      rw [evFF_pullSec, hy, hga, hg']
  · have hU : (U : X.Opens) = ⊥ := by
      by_contra h
      obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 h
      exact hne ⟨⟨x, hx⟩⟩
    haveI : Subsingleton Γ(X, (U : X.Opens)) := by rw [hU]; infer_instance
    haveI : Subsingleton Γ(idealSheafModule I.subschemeι, (U : X.Opens)) :=
      (idealSheafSectionsIncl_injective I.subschemeι U.1).subsingleton
    have hμU : μ ⁻¹ᵁ (U : X.Opens) = ⊥ := by rw [hU]; simp
    haveI : IsEmpty {Z : irreducibleComponents Y //
        componentGenericPoint Y Z ∈ μ ⁻¹ᵁ (U : X.Opens)} := by
      refine ⟨fun Z => ?_⟩
      have key : ∀ W : Y.Opens, W = ⊥ → componentGenericPoint Y Z.1 ∈ W → False := by
        rintro W rfl h
        exact h
      exact key _ hμU Z.2
    haveI : Subsingleton (G.divisorialSubmodule (μ ⁻¹ᵁ (U : X.Opens))) :=
      ⟨fun a b => Subtype.ext (funext fun Z => isEmptyElim Z)⟩
    exact ⟨fun a b _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

/-- A morphism of `𝒪_X`-modules bijective on the sections over every affine open is an
isomorphism. -/
private theorem isIso_of_bijective_app_affineOpens' {X : Scheme.{0}} {M N : X.Modules} (a : M ⟶ N)
    (ha : ∀ U : X.affineOpens, Function.Bijective (a.val.app (op U.1)).hom) : IsIso a := by
  let M' : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  let N' : TopCat.Sheaf AddCommGrpCat X := ⟨N.presheaf, N.isSheaf⟩
  let a' : M' ⟶ N' := ⟨a.mapPresheaf⟩
  have ha' : IsIso a' := TopCat.Sheaf.isIso_iff_isIso_basis
    (B := fun U : X.affineOpens => U.1)
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using X.isBasis_affineOpens)
    (fun U => (ConcreteCategory.isIso_iff_bijective _).2 (ha U))
  have : IsIso ((Scheme.Modules.toPresheaf X).map a) :=
    (TopCat.Sheaf.forget AddCommGrpCat X).map_isIso a'
  exact isIso_of_reflects_iso a (Scheme.Modules.toPresheaf X)

/-- **The ideal sheaf `ℐ` is `μ_*𝒪_Y(G)`.** If `μ : Y ⟶ X` is a birational morphism of integral
schemes, `Y` normal and locally Noetherian, and the ideals of `I` on the non-empty affine opens
are the sections of `μ_*𝒪_Y(G)`, then the ideal sheaf `ℐ_I ⊆ 𝒪_X` is isomorphic to
`μ_*𝒪_Y(G)` as an `𝒪_X`-module. -/
private theorem nonempty_idealSheafModule_iso_pushforward
    (hμ : Function.Bijective (functionFieldMap μ)) (hI : IsIdealOf μ G I) :
    Nonempty (idealSheafModule I.subschemeι ≅
      (Scheme.Modules.pushforward μ).obj G.divisorialSheaf) :=
  ⟨@asIso _ _ _ _ (tHom μ G I hI)
    (isIso_of_bijective_app_affineOpens' _ fun U => bijective_tFun μ G I hμ hI U)⟩

end Bridge

section NadelTwist

open CategoryTheory.Limits MonoidalCategory

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- For a Cartier divisor `C` the multiplication map `𝒪_Y(D) ⊗ 𝒪_Y(C) ⟶ 𝒪_Y(D + C)` is an
isomorphism, for an arbitrary divisor `D`, on any locally Noetherian normal scheme. -/
private theorem isIso_divisorialSheafTensorMul_of_isCartier' {Y : Scheme.{0}}
    [IsLocallyNoetherian Y] [IsNormal Y] {D C : Divisor Y} (hC : C.IsCartier) :
    IsIso (Divisor.divisorialSheafTensorMul D C) := by
  unfold Divisor.divisorialSheafTensorMul
  rw [PresheafOfModules.sheafificationAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact MMP.Threefold.isIso_sheafificationHomEquiv_symm_of_isLocallyBijective _
    (MMP.Threefold.isLocallyInjective_divisorialTensorMul hC)
    (MMP.Threefold.isLocallySurjective_divisorialTensorMul hC)

/-- **The twisted vanishing, for a compact `Y`.** -/
private theorem isZero_rightDerived_tensorPowModule_of_compactSpace'
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [MMP.Mori.IsVariety ℂ sX] (hXs : MMP.Mori.IsSmoothScheme sX)
    (hXp : IsProjectiveMorphism sX) {L : RDivisor X} {M H : Divisor X}
    (𝓛 : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property 𝓛]
    (h𝓛 : Nonempty (𝓛 ≅ H.divisorialSheaf)) (t : ℕ)
    (hML : MMP.Flips.IsRelativelyAmple sX
      (Divisor.toRDivisor M - (t : ℝ) • Divisor.toRDivisor H - L))
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{0}} {μ : Y ⟶ X} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [IsDominant μ] (hμ : MMP.Mori.IsBirationalMorphism μ) {G : Divisor Y}
    (hG : L.asymptoticMultiplierIdeal sX = multiplierIdealSections μ G)
    {KMμ : Divisor Y}
    {hKMμ : ∀ C : irreducibleComponents Y, μ (MMP.Mori.componentGenericPoint Y C) ∉ (K + M).supp}
    (hKM : (K + M).IsPullback μ hKMμ KMμ) {i : ℕ} (hi : 0 < i) :
    IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj
      ((Scheme.Modules.pushforward μ).obj (G + KMμ).divisorialSheaf ⊗
        @Stacks.Ample.tensorPowModule X 𝓛 ‹_› (-(t : ℤ)))) := by
  classical
  have hcart := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  have hHc : H.IsCartier := hcart H
  haveI := hHc.isInvertibleModule_divisorialSheaf
  have hBc : (-(t • H)).IsCartier := hcart _
  have hBμ := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ (-(t • H))
  obtain ⟨Bμ, hpB⟩ := hBc.exists_isPullback hBμ
  have hMc : (K + M).IsCartier := hcart _
  have hsum := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ
    (K + (M + -(t • H)))
  have hpS : (K + (M + -(t • H))).IsPullback μ hsum (KMμ + Bμ) :=
    Divisor.IsPullback.of_eq (add_assoc K M _)
      (Divisor.IsPullback.add hMc hBc (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant
        μ (K + M + -(t • H))) hKM hpB)
  have hML' : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor (M + -(t • H)) - L) := by
    have : Divisor.toRDivisor (M + -(t • H)) =
        Divisor.toRDivisor M - (t : ℝ) • Divisor.toRDivisor H := by
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]
    rw [this]
    exact hML
  have hvan := isZero_rightDerived_pushforward_of_asymptoticMultiplierIdeal_eq hXs hXp hML' hK hμ
    hG hsum hpS hi
  obtain ⟨eN⟩ := nonempty_tensorPowModule_neg_iso hHc t
  obtain ⟨e𝓛⟩ := h𝓛
  haveI h𝓛inv : Stacks.Ample.IsInvertibleModule X 𝓛 := ‹_›
  let eN' : Stacks.Ample.tensorPowModule X 𝓛 (-(t : ℤ)) ≅ (-(t • H)).divisorialSheaf :=
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X 𝓛
      H.divisorialSheaf e𝓛 (-(t : ℤ)) ≪≫ eN
  haveI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X 𝓛 (-(t : ℤ))) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X 𝓛 _
  have hBμc : Bμ.IsCartier := hpB.isCartier hBc
  obtain ⟨ePF⟩ := nonempty_pushforward_tensor_pullback_iso μ (G + KMμ).divisorialSheaf
    (Stacks.Ample.tensorPowModule X 𝓛 (-(t : ℤ)))
  haveI hiso : IsIso (Divisor.divisorialSheafTensorMul (G + KMμ) Bμ) :=
    isIso_divisorialSheafTensorMul_of_isCartier' hBμc
  let e3 : (G + KMμ).divisorialSheaf ⊗
      (Scheme.Modules.pullback μ).obj (Stacks.Ample.tensorPowModule X 𝓛 (-(t : ℤ))) ≅
      (G + (KMμ + Bμ)).divisorialSheaf :=
    whiskerLeftIso _ ((Scheme.Modules.pullback μ).mapIso eN' ≪≫
      (hpB.divisorialSheafIso (hBc := hBc)).symm) ≪≫
    @asIso _ _ _ _ (Divisor.divisorialSheafTensorMul (G + KMμ) Bμ) hiso ≪≫
    eqToIso (by rw [add_assoc])
  exact IsZero.of_iso hvan (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived
    i).mapIso (ePF.symm ≪≫ (Scheme.Modules.pushforward μ).mapIso e3))

/-- **Nadel vanishing for the twisted sheaves.** For `t` with `M - tH - L` ample,
`Hⁱ(X, μ_*𝒪_Y(G + (K + M)_Y) ⊗ 𝒪_X(H)^{⊗ -t}) = 0` for `i > 0`, where `μ_*𝒪_Y(G) = 𝒥(‖L‖)`. -/
private theorem subsingleton_cohomologyOverField_tensorPowModule_aux
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [MMP.Mori.IsVariety ℂ sX] (hXs : MMP.Mori.IsSmoothScheme sX)
    (hXp : IsProjectiveMorphism sX) {L : RDivisor X} {M H : Divisor X}
    (𝓛 : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property 𝓛]
    (h𝓛 : Nonempty (𝓛 ≅ H.divisorialSheaf)) (t : ℕ)
    (hML : MMP.Flips.IsRelativelyAmple sX
      (Divisor.toRDivisor M - (t : ℝ) • Divisor.toRDivisor H - L))
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{0}} {μ : Y ⟶ X} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsDominant μ] (hμ : MMP.Mori.IsBirationalMorphism μ) {G : Divisor Y}
    (hG : L.asymptoticMultiplierIdeal sX = multiplierIdealSections μ G)
    (hKMμ : ∀ C : irreducibleComponents Y, μ (MMP.Mori.componentGenericPoint Y C) ∉ (K + M).supp)
    {KMμ : Divisor Y} (hKM : (K + M).IsPullback μ hKMμ KMμ) {i : ℕ} (hi : 0 < i) :
    Subsingleton (cohomologyOverField ℂ sX
      ((Scheme.Modules.pushforward μ).obj (G + KMμ).divisorialSheaf ⊗
        @Stacks.Ample.tensorPowModule X 𝓛 ‹_› (-(t : ℤ))) i) := by
  classical
  haveI hXv : MMP.Mori.IsVariety ℂ sX := inferInstance
  by_cases hne : (rationalLinearSystemOver sX L).Nonempty
  swap
  · exfalso
    obtain ⟨U, hU, h1⟩ := nv_exists_one_mem_multiplierIdealSections μ
      hμ.functionFieldMap_bijective G
    rw [← hG] at h1
    obtain ⟨-, hloc⟩ := h1
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).1 hU
    obtain ⟨V, -, -, hmem⟩ := hloc x hx
    have h10 : (1 : X.functionField) = 0 :=
      AddSubmonoid.closure_induction (motive := fun x _ => x = 0)
        (fun h hh => absurd (let ⟨D, hD, _⟩ := hh; ⟨D, hD⟩) hne) rfl
        (fun x y _ _ hx hy => by rw [hx, hy, add_zero]) hmem
    exact one_ne_zero h10
  obtain ⟨D, hD, Dc, hw, hMI⟩ := exists_isMultiplierIdeal_asymptoticMultiplierIdeal
    hXv hXs L hne
  obtain ⟨Y', μ', hMI''⟩ := hMI
  obtain ⟨hlog, i1, i2, i3, i4, Kc, wK, F, -, -, -, hJ⟩ := hMI''
  haveI := i1
  haveI := i2
  haveI := i3
  haveI := i4
  haveI : IsProper μ' := isProper_of_isProjectiveMorphism μ' hlog.1
  haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace μ'
  have hcart : ∀ E : Divisor X, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  have hMc : (K + M).IsCartier := hcart _
  have hMμ' := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ' (K + M)
  obtain ⟨Mμ', hpb'⟩ := hMc.exists_isPullback hMμ'
  have hsec := MMP.Intersection.NadelTransfer.multiplierIdealSections_add_pullback_congr hMc hKM
    hpb' (hG.symm.trans hJ)
  obtain ⟨e⟩ := MMP.Intersection.NadelTransfer.nonempty_iso_pushforward_of_multiplierIdealSections_eq
    μ μ' hμ.functionFieldMap_bijective hlog.2.1.functionFieldMap_bijective _ _ hsec
  have hvan := isZero_rightDerived_tensorPowModule_of_compactSpace' hXs hXp 𝓛 h𝓛 t hML hK
    hlog.2.1 hJ hpb' hi
  have hz := hvan.of_iso (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived
    i).mapIso (whiskerRightIso e _))
  have h2 := (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
    X.ringCatSheaf ⊤ i _).1 hz
  rw [(cohomologyOverFieldAddEquivHgroup ℂ sX _ i).toEquiv.subsingleton_congr]
  exact AddCommGrpCat.subsingleton_of_isZero h2

end NadelTwist

section Twisted

open MonoidalCategory

/-- `μ_*𝒪_Y(G + B_Y) ≅ μ_*𝒪_Y(G) ⊗ 𝒪_X(B)` for a Cartier divisor `B` with pullback `B_Y`. -/
private theorem nonempty_pushforward_add_iso {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace X]
    [CompactSpace Y] (μ : Y ⟶ X) [IsDominant μ] (G : Divisor Y) {B : Divisor X}
    (hBc : B.IsCartier)
    {hB : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ B.supp}
    {Bμ : Divisor Y} (hpB : B.IsPullback μ hB Bμ) :
    Nonempty ((Scheme.Modules.pushforward μ).obj (G + Bμ).divisorialSheaf ≅
      (Scheme.Modules.pushforward μ).obj G.divisorialSheaf ⊗ B.divisorialSheaf) := by
  haveI := hBc.isInvertibleModule_divisorialSheaf
  have hBμc : Bμ.IsCartier := hpB.isCartier hBc
  obtain ⟨ePF⟩ := nonempty_pushforward_tensor_pullback_iso μ G.divisorialSheaf B.divisorialSheaf
  haveI hiso : IsIso (Divisor.divisorialSheafTensorMul G Bμ) :=
    isIso_divisorialSheafTensorMul_of_isCartier' hBμc
  let e3 : G.divisorialSheaf ⊗ (Scheme.Modules.pullback μ).obj B.divisorialSheaf ≅
      (G + Bμ).divisorialSheaf :=
    whiskerLeftIso _ (hpB.divisorialSheafIso (hBc := hBc)).symm ≪≫
      @asIso _ _ _ _ (Divisor.divisorialSheafTensorMul G Bμ) hiso
  exact ⟨((Scheme.Modules.pushforward μ).mapIso e3).symm ≪≫ ePF⟩

end Twisted

section Vanishing

open MonoidalCategory

/-- An ample Cartier divisor is an ample `ℝ`-divisor. -/
private theorem isRelativelyAmple_toRDivisor {Y Z : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ Z} {H : Divisor Y}
    (hH : Flips.IsRelativelyAmpleCartier f H) :
    Flips.IsRelativelyAmple f (Divisor.toRDivisor H) :=
  ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩

/-- The ideal `𝒥_m = 𝒥(‖mD + H‖)` as an ideal sheaf of codimension at least two, with Nadel
vanishing for its twists. -/
private theorem exists_ideal_vanishing
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {D : RDivisor X} (hD : D.IsSigmaNegativePart sX 0) {H : Divisor X}
    (hH : Flips.IsRelativelyAmpleCartier sX H)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property H.divisorialSheaf]
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) (M : Divisor X) (m : ℕ)
    (hm : 1 ≤ m) (N : ℕ)
    (hamp : ∀ t : ℕ, t < N → Flips.IsRelativelyAmple sX
      (Divisor.toRDivisor M - (t : ℝ) • Divisor.toRDivisor H -
        ((m : ℝ) • D + Divisor.toRDivisor H))) :
    ∃ I : X.IdealSheafData, 2 ≤ closedsCodimension I.support ∧
      ∀ t : ℕ, t < N → ∀ i : ℕ, 0 < i →
        Subsingleton (cohomologyOverField ℂ sX
          ((idealSheafModule I.subschemeι ⊗ (K + M).divisorialSheaf) ⊗
            @Stacks.Ample.tensorPowModule X H.divisorialSheaf ‹_› (-(t : ℤ))) i) := by
  classical
  haveI hXv : MMP.Mori.IsVariety ℂ sX := inferInstance
  haveI hXi : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  have hXs : MMP.Mori.IsSmoothScheme sX := (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  have hXp : IsProjectiveMorphism sX := by
    obtain ⟨N', i', hi', hcomp⟩ := isProjectiveMorphism_of_isProjective_of_isAffine sX
      hD.isPseudoEffectiveOver.1
    exact ⟨N', i', hi', hcomp⟩
  have hHamp := isRelativelyAmple_toRDivisor hH
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨I, hI, hcod⟩ :=
    IsSigmaNegativePart.two_le_closedsCodimension_support_asymptoticMultiplierIdeal hD hHamp hmpos
  refine ⟨I, hcod, ?_⟩
  have hbig : ((m : ℝ) • D + Divisor.toRDivisor H).IsBigOver sX := by
    have hAbig : (Divisor.toRDivisor H).IsBigOver sX :=
      isBigOver_of_isRelativelyAmple sX hD.isPseudoEffectiveOver.1 hHamp
    have h := IsBigOver.add_of_isPseudoEffectiveOver hAbig
      (hD.isPseudoEffectiveOver.smul hmpos)
    rwa [add_comm] at h
  have hne := hbig.rationalLinearSystemOver_nonempty
  obtain ⟨D', hD', Dc, hw, hMI⟩ := exists_isMultiplierIdeal_asymptoticMultiplierIdeal
    hXv hXs ((m : ℝ) • D + Divisor.toRDivisor H) hne
  obtain ⟨Y', μ', hMI''⟩ := hMI
  obtain ⟨hlog, i1, i2, i3, i4, Kc, wK, F, -, -, -, hJ⟩ := hMI''
  haveI := i1
  haveI := i2
  haveI := i3
  haveI := i4
  haveI : IsProper μ' := isProper_of_isProjectiveMorphism μ' hlog.1
  haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace μ'
  have hcart : ∀ E : Divisor X, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  have hMc : (K + M).IsCartier := hcart _
  have hMμ' := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ' (K + M)
  obtain ⟨Mμ', hpb'⟩ := hMc.exists_isPullback hMμ'
  obtain ⟨G, hG⟩ : ∃ G : Divisor Y',
      ((m : ℝ) • D + Divisor.toRDivisor H).asymptoticMultiplierIdeal sX =
        MMP.Intersection.multiplierIdealSections μ' G := ⟨_, hJ⟩
  have hIdeal : IsIdealOf μ' G I := fun U _ => by rw [← hG]; exact hI U
  obtain ⟨eI⟩ := nonempty_idealSheafModule_iso_pushforward μ' G I
    hlog.2.1.functionFieldMap_bijective hIdeal
  obtain ⟨eP⟩ := nonempty_pushforward_add_iso μ' G hMc hpb'
  let e : idealSheafModule I.subschemeι ⊗ (K + M).divisorialSheaf ≅
      (Scheme.Modules.pushforward μ').obj (G + Mμ').divisorialSheaf :=
    whiskerRightIso eI _ ≪≫ eP.symm
  intro t ht i hi
  have hvan := subsingleton_cohomologyOverField_tensorPowModule_aux
    hXs hXp H.divisorialSheaf ⟨Iso.refl _⟩ t (hamp t ht) hK hlog.2.1 hG hMμ' hpb' hi
  haveI := hvan
  exact (cohomologyOverFieldIso ℂ sX (whiskerRightIso e _) i).toLinearEquiv.toEquiv.subsingleton

end Vanishing

section Sections

open MonoidalCategory

/-- The ideal sheaf of a closed subscheme of a locally Noetherian scheme is coherent. -/
private theorem isCoherent_idealSheafModule {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : SheafOfModules.IsCoherent (idealSheafModule I.subschemeι) := by
  haveI : IsLocallyNoetherian I.subscheme := inferInstance
  have h1 : SheafOfModules.IsCoherent (𝟙_ X.Modules) :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit _
  have h2 : SheafOfModules.IsCoherent (𝟙_ I.subscheme.Modules) :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit _
  have h3 : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward I.subschemeι).obj
      (𝟙_ I.subscheme.Modules)) := isCoherent_pushforward_of_isClosedImmersion _ _
  exact Stacks.AlgebraicGeometry.ProperMapping.isCoherent_kernel_modules h1 h3 _

/-- The comparison `h⁰(C, 𝒪_X(B)|_C) ≤ h⁰(X, 𝒪_X(B))` for a complete intersection `C` missing the
cosupport of the ideal `I`. -/
private theorem finrank_pullback_le_h0
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X] (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    {r : ℕ} (s : Fin r → Γ(L, ⊤)) (I : X.IdealSheafData) (B : Divisor X)
    (hmul : ∀ j : Fin r,
      Mono ((ρ_ ((idealSheafModule I.subschemeι ⊗ B.divisorialSheaf) ⊗
          (Scheme.Modules.pushforward (MMP.Intersection.sectionZeroScheme L s j).subschemeι).obj
            (𝟙_ _))).inv ≫
        ((idealSheafModule I.subschemeι ⊗ B.divisorialSheaf) ⊗
          (Scheme.Modules.pushforward (MMP.Intersection.sectionZeroScheme L s j).subschemeι).obj
            (𝟙_ _)) ◁
          ((SheafOfModules.unitHomEquiv L).symm
            ((Stacks.NonvanishingSpelling.sectionsEquiv X L).symm (s j)) : 𝟙_ X.Modules ⟶ L)))
    (hvan : ∀ i : ℕ, 1 ≤ i → ∀ t : ℕ, 1 ≤ t → t ≤ r →
      Subsingleton (cohomologyOverField ℂ sX
        ((idealSheafModule I.subschemeι ⊗ B.divisorialSheaf) ⊗
          @Stacks.Ample.tensorPowModule X L ‹_› (-(t : ℤ))) i))
    (hdisj : Disjoint I.support (MMP.Intersection.sectionZeroScheme L s r).support) :
    Module.finrank ℂ (cohomologyOverField ℂ
        ((MMP.Intersection.sectionZeroScheme L s r).subschemeι ≫ sX)
        ((Scheme.Modules.pullback (MMP.Intersection.sectionZeroScheme L s r).subschemeι).obj
          B.divisorialSheaf) 0) ≤ B.h0 ℂ sX := by
  haveI hv : MMP.Mori.IsVariety ℂ sX := inferInstance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI := isCoherent_idealSheafModule I
  have hmon : Mono (C := X.Modules) (Stacks.IdealSheafSequence.divisorIdealMap I) :=
    (Stacks.IdealSheafSequence.divisorIdeal_shortExact I).choose_spec.mono_f
  obtain ⟨hcoh, hmono, hfin, hle⟩ :=
    @Divisor.finrank_cohomologyOverField_ideal_tensor_divisorialSheaf_le X sX _ _ _ _
      (idealSheafModule I.subschemeι) (isCoherent_idealSheafModule I)
      (Stacks.IdealSheafSequence.divisorIdealMap I) hmon B
  haveI := hfin
  have h1 := MMP.Intersection.finrank_cohomologyOverField_tensor_sectionZeroScheme_le sX L
    (idealSheafModule I.subschemeι ⊗ B.divisorialSheaf) s hmul hvan
  obtain ⟨-, h2⟩ := MMP.Intersection.isIso_and_finrank_cohomologyOverField_eq_of_disjoint_support
    sX I (MMP.Intersection.sectionZeroScheme L s r) hdisj B.divisorialSheaf
  rw [← h2]
  exact h1.trans hle

end Sections

section Ample

/-- A divisor whose divisorial sheaf is the pullback of `𝒪(1)` along a closed immersion into
projective space is ample. -/
private theorem isRelativelyAmpleCartier_of_nonempty_iso
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {N : ℕ} {ι : X ⟶ ProjSpace ℂ (ULift.{0} (Fin (N + 1)))}
    [IsClosedImmersion ι] (hιs : ι ≫ ProjSpace.toSpec ℂ _ = sX) {H : Divisor X}
    (hH : Nonempty (H.divisorialSheaf ≅
      (Scheme.Modules.pullback ι).obj (ProjSpace.twistOne ℂ _))) :
    Flips.IsRelativelyAmpleCartier sX H := by
  obtain ⟨eH⟩ := hH
  haveI : IsAffine (Spec (.of ℂ)) := inferInstance
  let e := ProjSpace.isoProjectiveSpaceOver ℂ N
  let i' : X ⟶ projectiveSpaceOver N (Spec (.of ℂ)) := ι ≫ e.hom
  have hamp0 := MMP.Positivity.isAmple_pullback_projectiveSpaceTwistingSheaf N i'
  let L0 := (Scheme.Modules.pullback i').obj
    (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf N (Spec (.of ℂ)))
  have hcart : H.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1 H
  haveI := hcart.isInvertibleModule_divisorialSheaf
  let isoL : (Scheme.Modules.pullback ι).obj (ProjSpace.twistOne ℂ _) ≅ L0 :=
    ((Scheme.Modules.pullback ι).mapIso (ProjSpace.twistOneIsoPullback ℂ N)).symm ≪≫
      (Scheme.Modules.pullbackComp ι e.hom).app _
  have hampB : Stacks.Ample.IsAmple X H.divisorialSheaf :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ (eH ≪≫ isoL)).2 hamp0
  have hrel := ((Stacks.AmpleRelativeFiniteType.tfae_six sX H.divisorialSheaf).out 1 2).1 hampB
  exact ⟨hcart, hrel.2⟩

end Ample

section Dimension

private theorem coheight_le_of_topologicalKrullDim_eq {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] {n : ℕ} (hdim : topologicalKrullDim X = n) (x : X) :
    Order.coheight x ≤ n := by
  haveI : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  haveI : LocallyOfFiniteType sX := inferInstance
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX x
  rw [hdim] at h
  haveI : Nonempty ↑(closure ({x} : Set X)) := ⟨⟨x, subset_closure rfl⟩⟩
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({x} : Set X)) :=
    Stacks.TwistedSheafEuler.topologicalKrullDim_nonneg
  revert h0 h
  generalize topologicalKrullDim (closure ({x} : Set X)) = a
  intro h h0
  induction a using WithBot.recBotCoe with
  | bot => simp at h0
  | coe a =>
    have h' : a + Order.coheight x = n := by exact_mod_cast h
    calc Order.coheight x ≤ a + Order.coheight x := le_add_self
      _ = n := h'

private theorem isEmpty_primeDivisor_of_topologicalKrullDim_eq_zero {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [IsNormal X]
    (hdim : topologicalKrullDim X = ((0 : ℕ) : WithBot ℕ∞)) : IsEmpty (PrimeDivisor X) :=
  ⟨fun P => by
    have h := coheight_le_of_topologicalKrullDim_eq (sX := sX) hdim P.genericPoint
    rw [P.coheight_genericPoint] at h
    exact absurd h (by decide)⟩

end Dimension

section Main

open MonoidalCategory

/-- The sheaf `𝒥 ⊗ 𝒪_X(B)` is coherent. -/
private theorem isCoherent_ideal_tensor_divisorialSheaf
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X] (I : X.IdealSheafData) (B : Divisor X) :
    (idealSheafModule I.subschemeι ⊗ B.divisorialSheaf : X.Modules).IsCoherent := by
  have hmon : Mono (C := X.Modules) (Stacks.IdealSheafSequence.divisorIdealMap I) :=
    (Stacks.IdealSheafSequence.divisorIdeal_shortExact I).choose_spec.mono_f
  exact (@Divisor.finrank_cohomologyOverField_ideal_tensor_divisorialSheaf_le X sX _ _ _ _
      (idealSheafModule I.subschemeι) (isCoherent_idealSheafModule I)
      (Stacks.IdealSheafSequence.divisorIdealMap I) hmon B).1

set_option maxHeartbeats 1000000 in
/-- **Linear growth for a movable divisor of positive degree.** Let `X` be a smooth projective
variety of dimension `n` over `ℂ`, `ι : X ⟶ ℙᴺ_ℂ` a closed immersion over `ℂ` and `H` a divisor
with `𝒪_X(H) ≅ ι^* 𝒪(1)`. If `D` is a pseudo-effective `ℝ`-divisor with `N_σ(D) = 0` and
`deg_H(D) > 0`, then there are a divisor `A₀` and a real `c₀` with
`m deg_H(D) + c₀ ≤ h⁰(X, 𝒪_X(⌊mD⌋ + A₀))` for every integer `m ≥ 1`. -/
@[mmp "lem_nud_growth_movable"]
public theorem IsSigmaNegativePart.exists_mul_hyperplaneDegree_add_le_h0_roundDown
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {n : ℕ} (hdim : topologicalKrullDim X = n)
    {N : ℕ} {ι : X ⟶ ProjSpace ℂ (ULift.{0} (Fin (N + 1)))} [IsClosedImmersion ι]
    (hιs : ι ≫ ProjSpace.toSpec ℂ _ = sX) {H : Divisor X}
    (hH : Nonempty (H.divisorialSheaf ≅ (Scheme.Modules.pullback ι).obj (ProjSpace.twistOne ℂ _)))
    {D : RDivisor X} (hD : D.IsSigmaNegativePart sX 0)
    (hdeg : 0 < hyperplaneDegree sX n hdim.le H D) :
    ∃ (A₀ : Divisor X) (c₀ : ℝ), ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * hyperplaneDegree sX n hdim.le H D + c₀ ≤
        (Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown ((m : ℝ) • D) + A₀) : ℝ) := by
  classical
  haveI hXv : MMP.Mori.IsVariety ℂ sX := inferInstance
  haveI hXi : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  have hXs : MMP.Mori.IsSmoothScheme sX := (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  have hcart : ∀ E : Divisor X, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    haveI := isEmpty_primeDivisor_of_topologicalKrullDim_eq_zero (sX := sX) hdim
    have h0 : D = 0 := Finsupp.ext fun P => isEmptyElim P
    rw [h0, map_zero] at hdeg
    exact lt_irrefl _ hdeg
  have hamp := isRelativelyAmpleCartier_of_nonempty_iso hιs hH
  haveI hHinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      H.divisorialSheaf := (hcart H).isInvertibleModule_divisorialSheaf
  obtain ⟨K, hK⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme sX hXs hdim
  obtain ⟨c, hc1, hc⟩ := exists_isRelativelyAmple_roundDown_add_smul_sub hamp D n
  obtain ⟨c₁, hc₁0, hc₁⟩ :=
    exists_mul_hyperplaneDegree_sub_le_hyperplaneDegree_roundDown sX n hdim.le H D
  let Mf : ℕ → Divisor X := fun m =>
    DivisorWithCoeffs.roundDown ((m : ℝ) • D) + (c + n) • H
  have hampM : ∀ m t : ℕ, t < n → Flips.IsRelativelyAmple sX
      (Divisor.toRDivisor (Mf m) - (t : ℝ) • Divisor.toRDivisor H -
        ((m : ℝ) • D + Divisor.toRDivisor H)) := by
    intro m t ht
    have h := hc m t ht
    convert h using 1
    simp only [Mf, map_add, map_nsmul]
    module
  have hex : ∀ m : {m : ℕ // 1 ≤ m}, ∃ I : X.IdealSheafData,
      2 ≤ closedsCodimension I.support ∧ ∀ t : ℕ, t < n → ∀ i : ℕ, 0 < i →
        Subsingleton (cohomologyOverField ℂ sX
          ((idealSheafModule I.subschemeι ⊗ (K + Mf m.1).divisorialSheaf) ⊗
            @Stacks.Ample.tensorPowModule X H.divisorialSheaf ‹_› (-(t : ℤ))) i) :=
    fun m => exists_ideal_vanishing hD hamp hK (Mf m.1) m.1 m.2 n (hampM m.1)
  choose I hIcod hIvan using hex
  let 𝒢 : {m : ℕ // 1 ≤ m} → X.Modules := fun m =>
    idealSheafModule (I m).subschemeι ⊗ (K + Mf m.1).divisorialSheaf
  haveI hcoh : ∀ m, SheafOfModules.IsCoherent (𝒢 m) := fun m =>
    isCoherent_ideal_tensor_divisorialSheaf (sX := sX) (I m) (K + Mf m.1)
  obtain ⟨s, hs, hsm⟩ := exists_isSmoothCISequence_and_mono_and_le_closedsCodimension hdim hιs
    H.divisorialSheaf hH (r := n - 1) (by omega) 𝒢 (fun m => (I m).support) hIcod
  let W := sectionZeroScheme H.divisorialSheaf s (n - 1)
  obtain ⟨hC, -⟩ :=
    IsSmoothCISequence.exists_topologicalKrullDim_eq_one_degreeOn_eq hdim hn hs (0 : Divisor X)
  haveI : IsProper (W.subschemeι ≫ sX) := inferInstance
  let χ : ℤ := ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * (Module.finrank ℂ
    (cohomologyOverField ℂ (W.subschemeι ≫ sX) (SheafOfModules.unit W.subscheme.ringCatSheaf) k) : ℤ)
  refine ⟨K + (c + n) • H, hyperplaneDegree sX n hdim.le H (Divisor.toRDivisor K) +
    ((c : ℝ) + n) * hyperplaneDegree sX n hdim.le H (Divisor.toRDivisor H) - c₁ + χ, ?_⟩
  intro m hm
  let mm : {m : ℕ // 1 ≤ m} := ⟨m, hm⟩
  have hBeq : DivisorWithCoeffs.roundDown ((m : ℝ) • D) + (K + (c + n) • H) = K + Mf m := by
    simp only [Mf]; abel
  rw [hBeq]
  have hdisj : Disjoint (I mm).support W.support := by
    rw [disjoint_iff]
    have h := (hsm mm).2
    rw [MMP.Flips.le_closedsCodimension_iff_le_coheight] at h
    refine eq_bot_iff.2 fun x hx => ?_
    exfalso
    have h4 := h x hx
    have h5 := coheight_le_of_topologicalKrullDim_eq (sX := sX) hdim x
    have h6 : ((n - 1 : ℕ) : ℕ∞) + 2 ≤ n := h4.trans h5
    have h7 : ((n - 1 + 2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast h6
    have h8 : n - 1 + 2 ≤ n := by exact_mod_cast h7
    omega
  have h1 := finrank_pullback_le_h0 H.divisorialSheaf s (I mm) (K + Mf m) (hsm mm).1
    (fun i hi t ht1 htr => hIvan mm t (by omega) i hi) hdisj
  haveI := (hcart (K + Mf m)).isInvertibleModule_divisorialSheaf
  have h2 := MMP.Mori.degreeOn_add_eulerChar_le_finrank_cohomologyOverField_zero ℂ sX
    W.subschemeι hC.le (K + Mf m).divisorialSheaf
  obtain ⟨hC', h3⟩ :=
    IsSmoothCISequence.exists_topologicalKrullDim_eq_one_degreeOn_eq hdim hn hs (K + Mf m)
  have h3' : ((MMP.Mori.degreeOn ℂ sX W.subschemeι hC.le (K + Mf m).divisorialSheaf : ℤ) : ℝ) =
      hyperplaneDegree sX n hdim.le H (Divisor.toRDivisor (K + Mf m)) := h3
  have hdegB : hyperplaneDegree sX n hdim.le H (Divisor.toRDivisor (K + Mf m)) =
      hyperplaneDegree sX n hdim.le H (Divisor.toRDivisor K) +
        hyperplaneDegree sX n hdim.le H
          (Divisor.toRDivisor (DivisorWithCoeffs.roundDown ((m : ℝ) • D))) +
        ((c : ℝ) + n) * hyperplaneDegree sX n hdim.le H (Divisor.toRDivisor H) := by
    simp only [Mf, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_add]
    ring
  have hZ : (MMP.Mori.degreeOn ℂ sX W.subschemeι hC.le (K + Mf m).divisorialSheaf : ℤ) + χ ≤
      ((Divisor.h0 ℂ sX (K + Mf m) : ℕ) : ℤ) := by
    refine le_trans h2 ?_
    exact_mod_cast h1
  have hR : ((MMP.Mori.degreeOn ℂ sX W.subschemeι hC.le (K + Mf m).divisorialSheaf : ℤ) : ℝ) +
      (χ : ℝ) ≤ ((Divisor.h0 ℂ sX (K + Mf m) : ℕ) : ℝ) := by
    exact_mod_cast hZ
  have h4 := hc₁ m
  linarith

end Main

end MMP.Mori.RDivisor

end
