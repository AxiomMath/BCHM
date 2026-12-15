module
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Finite
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootFieldIsField
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatesRootCover

/-!
# A semistable root model of a contraction dominates its total space

Let `f : X ⟶ Y` be a contraction of normal projective varieties over a field `k` of
characteristic zero, with normalized data `(b, φ)`, `b ≥ 1`, and let `π : X̃ ⟶ X` be its root
cover, the normalization of `X` in `L = k(X)[t]/(t^b - φ)`. For a semistable root model
`(T, ω_T, α, Σ_T, V, h, ρ, ν)` of `f` (`IsSemistableRootModel`), the morphism `π ∘ ρ : V ⟶ X`
is surjective: `ρ` is surjective, since `V` maps birationally onto the unique irreducible
component of `X̃ ×_Y T` dominating `T`, whose image in `X̃` is closed and contains the generic
fibre of `X̃ ⟶ Y`; and `π` is surjective, being the normalization of `X` in a finite field
extension of `k(X)`.

## Main results

* `IsSemistableRootModel.surjective_comp_fromNormalization`: for a semistable root model,
  `π ∘ ρ : V ⟶ X` is surjective.

## Implementation notes

Ambro [Ambro2004] states this for a klt-trivial fibration of normal projective complex varieties
with normalized data `(b, φ, D)`. `IsSemistableRootModel.surjective_comp_fromNormalization` assumes
less about `f`: `X` and `Y` are normal projective varieties over `k`, `f` is dominant with
`f.app U` an isomorphism for every open `U ⊆ Y` (`f_* 𝒪_X = 𝒪_Y`), `(b, φ)` is normalized for `f`
with `b ≥ 1`, the group `μ_b` of `b`-th roots of unity lies in `k(X)` (the hypothesis that
`t^b - 1` splits over `k(X)`, replacing `μ_b ⊆ ℂ ⊆ ℂ(X)`), and `k` has characteristic zero. The
boundary `B`, the form `Ω` and the divisor `D` enter only through the predicate
`IsSemistableRootModel`. The root cover is spelled as in that predicate: `π` is the morphism
`Scheme.Hom.fromNormalization` of `Spec L ⟶ Spec k(X) ⟶ X`, and surjectivity is Mathlib's
`AlgebraicGeometry.Surjective`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- A morphism between schemes separated over a field is separated. -/
private theorem rcd_isSeparated_of_over {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IsSeparated sX] [IsSeparated sY]
    (f : X ⟶ Y) : IsSeparated f := by
  haveI : IsSeparated (terminal.from (Spec (.of k))) := inferInstance
  haveI : IsSeparated (sX ≫ terminal.from (Spec (.of k))) := inferInstance
  haveI : IsSeparated (sY ≫ terminal.from (Spec (.of k))) := inferInstance
  haveI : IsSeparated (f ≫ sY ≫ terminal.from (Spec (.of k))) := by
    have : f ≫ sY ≫ terminal.from (Spec (.of k)) = sX ≫ terminal.from (Spec (.of k)) :=
      terminal.hom_ext _ _
    rw [this]; infer_instance
  exact IsSeparated.of_comp f (sY ≫ terminal.from (Spec (.of k)))

/-- A dominant morphism `ℓ : V ⟶ Z` to a closed subscheme `Z` of `X̃ ×_Y T`, such that
`V ⟶ T` is proper, is surjective, when `X̃ ⟶ Y` is separated. -/
private theorem rcd_surjective_of_isProper {Xt X Y T V Zs : Scheme.{u}} (π : Xt ⟶ X)
    (f : X ⟶ Y) [IsSeparated (π ≫ f)] (α : T ⟶ Y) (ρ : V ⟶ Xt) (h : V ⟶ T)
    (w : ρ ≫ π ≫ f = h ≫ α) [IsProper h] (ι : Zs ⟶ pullback (π ≫ f) α)
    [IsClosedImmersion ι] (ℓ : V ⟶ Zs) (hℓ : ℓ ≫ ι = pullback.lift ρ h (by simpa using w))
    [IsDominant ℓ] : Function.Surjective ℓ := by
  haveI : IsSeparated (ι ≫ pullback.snd (π ≫ f) α) := inferInstance
  have hℓg : ℓ ≫ ι ≫ pullback.snd (π ≫ f) α = h := by
    rw [← Category.assoc, hℓ, pullback.lift_snd]
  haveI : IsProper (ℓ ≫ ι ≫ pullback.snd (π ≫ f) α) := by
    rw [hℓg]
    infer_instance
  haveI : IsProper ℓ := IsProper.of_comp ℓ (ι ≫ pullback.snd (π ≫ f) α)
  have h1 : IsClosed (Set.range ℓ) := (Scheme.Hom.isClosedMap ℓ).isClosed_range
  have h2 : DenseRange ℓ := IsDominant.denseRange
  rw [← Set.range_eq_univ, ← h1.closure_eq, h2.closure_range]

/-- **A semistable root model dominates the source.** Let `f : X ⟶ Y` be a dominant morphism of
normal projective varieties over a field `k` of characteristic zero with `f.app U` an isomorphism
for every open `U`, let `(b, φ)` be normalized for `f` with `b ≥ 1`, and suppose `t^b - 1` splits
over `k(X)`. Let `π : X̃ ⟶ X` be the root cover, the normalization of `X` in
`k(X)[t]/(t^b - φ)`. For a semistable root model `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` of `f`, the
morphism `π ∘ ρ : V ⟶ X` is surjective. -/
@[mmp "lem_msp_model_dominant"]
public theorem IsSemistableRootModel.surjective_comp_fromNormalization {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    {f : X ⟶ Y} [IsDominant f] (hf : ∀ U : Y.Opens, IsIso (f.app U))
    {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν) :
    Surjective (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) := by
  classical
  haveI := hX
  haveI := hY
  haveI := hM.isProjectiveVariety_T
  haveI := hM.isProjectiveVariety_V
  haveI : IsProper sX := (IsProjectiveMorphism.isProjective hX.isProjective).isProper
  haveI : IsProper sY := (IsProjectiveMorphism.isProjective hY.isProjective).isProper
  haveI : IsProper sT :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_T.isProjective).isProper
  haveI : IsProper (h ≫ sT) :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_V.isProjective).isProper
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    IsNormalizedData.isField_adjoinRoot hφ hb hsplit
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp hfield⟩
  have gi := rc_geometricallyIntegral sY hf hφ hb hsplit
  set j := Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X) with hj
  haveI : IsIntegral j.normalization := inferInstance
  obtain ⟨Z, hZ, hd, ℓ, hℓ, hbir⟩ := hM.exists_isBirationalMorphism
  haveI : IsProper (α ≫ sY) := by
    rw [hM.α_comp_sY]
    infer_instance
  haveI : IsProper α := IsProper.of_comp α sY
  haveI : IsDominant ℓ := hbir.isDominant
  haveI : IsSeparated f := rcd_isSeparated_of_over (sX := sX) (sY := sY) f
  haveI : IsSeparated (j.fromNormalization ≫ f) := inferInstance
  haveI : IsProper h := IsProper.of_comp h sT
  have hℓs : Function.Surjective ℓ :=
    rcd_surjective_of_isProper j.fromNormalization f α ρ h hM.ρ_comp _ ℓ hℓ
  haveI : GeometricallyIrreducible
      ((j.fromNormalization ≫ f).fiberToSpecResidueField (genericPoint Y)) := inferInstance
  haveI : Surjective ρ :=
    ⟨surjective_of_component (j.fromNormalization ≫ f) α hM.surjective_α.surj inferInstance ρ h
      hM.ρ_comp Z hZ hd ℓ hℓ hℓs⟩
  haveI : Surjective j.fromNormalization :=
    ⟨(isFinite_surjective_isNormal_normalization_adjoinRoot sX
      (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))).2.1⟩
  infer_instance

end MMP.Flips
