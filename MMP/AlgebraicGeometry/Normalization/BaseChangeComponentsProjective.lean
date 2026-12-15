module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.ProjectivePermanence
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Curves.NormalizationSmooth
public import MMP.AlgebraicGeometry.Morphisms.Birational.NormalizationFinite
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Connected components of a normalized base change are normal projective varieties

For a projective morphism of schemes `f : X ⟶ B`, a projective variety `g : B' ⟶ Spec k` over a
field `k` and a morphism `p : B' ⟶ B`, every connected component of the normalization `X'` of the
fibre product `X ×_B B'` is open, and the open subscheme of `X'` supported on such a component is
a normal variety over `k` which is projective over `k`. Here `X'` is viewed over `k` through the
composite `X' ⟶ X ×_B B' ⟶ B' ⟶ Spec k`.

## Main results

* `connectedComponent_normalization_pullback_isNormal_isVariety_isGrothendieckProjective`:
  every connected component of the normalization of `X ×_B B'` is an open subscheme which is
  normal, a variety over `k`, and projective over `k`.

## Implementation notes

The result holds for an arbitrary projective morphism `f : X ⟶ B` of schemes, an arbitrary
morphism `p : B' ⟶ B` and an arbitrary field `k`. No variety structure on `X` or `B` is needed:
`X ×_B B' ⟶ B'` is projective as a base change of `f`, hence `X ×_B B'` is of finite type over
`k` through `B'`.

The normalization is `AlgebraicGeometry.Scheme.normalizationScheme`, which is defined when every
quasi-compact open has finitely many irreducible components; a proof `hY` of this for `X ×_B B'`
is taken as an argument (it holds since `X ×_B B'` is noetherian, and the normalization does not
depend on the proof).

A connected component is described by a point `x` of `X'`: the conclusion is an open `U` of `X'`
whose underlying set is `connectedComponent x`, such that `U` is normal, and such that the
composite `U ⟶ X' ⟶ X ×_B B' ⟶ B' ⟶ Spec k` is a variety and a projective morphism.

## References

* [Stacks, Tag 035E], [Stacks, Tag 033N], [Stacks, Tag 01W7]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace MMP

/-- **Connected components of a normalized base change.** Let `f : X ⟶ B` be projective,
`g : B' ⟶ Spec k` a projective variety and `p : B' ⟶ B` a morphism. Every connected component
of the normalization `X'` of `X ×_B B'` is an open subscheme `U` which is normal and, with the
structure morphism `U ⟶ X' ⟶ X ×_B B' ⟶ B' ⟶ Spec k`, a projective variety over `k`. -/
@[mmp "lem_tsr_normalized_base_change_components_projective"]
public theorem connectedComponent_normalization_pullback_isNormal_isVariety_isGrothendieckProjective
    (k : Type u) [Field k] {X B B' : Scheme.{u}} (f : X ⟶ B) (p : B' ⟶ B)
    (g : B' ⟶ Spec (.of k)) (hf : IsGrothendieckProjective f) (hg : IsVariety k g)
    (hgp : IsGrothendieckProjective g)
    (hY : ∀ U : (pullback f p).Opens, IsCompact (U : Set ↥(pullback f p)) →
      (irreducibleComponents U).Finite)
    (x : (pullback f p).normalizationScheme hY) :
    ∃ U : ((pullback f p).normalizationScheme hY).Opens,
      (U : Set ↥((pullback f p).normalizationScheme hY)) = connectedComponent x ∧
      IsNormal U ∧
      IsVariety k (U.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p ≫ g) ∧
      IsGrothendieckProjective (U.ι ≫ (pullback f p).normalization hY ≫ pullback.snd f p ≫ g) := by
  have hsnd : IsGrothendieckProjective (pullback.snd f p) :=
    IsProjective.of_isPullback (IsPullback.of_hasPullback f p).flip hf
  have hs : IsGrothendieckProjective (pullback.snd f p ≫ g) := hsnd.comp hgp
  have := hs.locallyOfFiniteType
  have := hs.quasiCompact
  have hsep : IsSeparated (pullback.snd f p ≫ g) := hs.isSeparated
  obtain ⟨-, hfin, -⟩ := normalization_structure_of_locallyOfFiniteType k
    (pullback.snd f p ≫ g) hY
  have : IsNormal ((pullback f p).normalizationScheme hY) :=
    Scheme.isNormal_normalizationScheme _ hY
  have hνs : LocallyOfFiniteType ((pullback f p).normalization hY ≫ pullback.snd f p ≫ g) := by
    have := hfin
    infer_instance
  have : IsLocallyNoetherian ((pullback f p).normalizationScheme hY) :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((pullback f p).normalization hY ≫ pullback.snd f p ≫ g)
  have hνq : QuasiCompact ((pullback f p).normalization hY ≫ pullback.snd f p ≫ g) := by
    have := hfin
    infer_instance
  have : CompactSpace ((pullback f p).normalizationScheme hY) :=
    QuasiCompact.compactSpace_of_compactSpace
      ((pullback f p).normalization hY ≫ pullback.snd f p ≫ g)
  obtain ⟨⟨V, hV, hVi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal
    (X := (pullback f p).normalizationScheme hY)
  refine ⟨V (ConnectedComponents.mk x), ?_, (hVi _).2, ?_, ?_⟩
  · rw [hV, connectedComponents_preimage_singleton]
  · have := (hVi (ConnectedComponents.mk x)).1
    have hcl : IsClosedImmersion (V (ConnectedComponents.mk x)).ι := by
      refine IsClosedImmersion.of_isPreimmersion _ ?_
      rw [Scheme.Opens.range_ι, hV, connectedComponents_preimage_singleton]
      exact isClosed_connectedComponent
    have : IsFinite (V (ConnectedComponents.mk x)).ι := inferInstance
    have := hfin
    have : IsFinite ((V (ConnectedComponents.mk x)).ι ≫ (pullback f p).normalization hY) :=
      inferInstance
    have := hs.isSeparated
    have : IsSeparated ((V (ConnectedComponents.mk x)).ι ≫ (pullback f p).normalization hY ≫
        pullback.snd f p ≫ g) := inferInstance
    have : LocallyOfFiniteType ((V (ConnectedComponents.mk x)).ι ≫
        (pullback f p).normalization hY ≫ pullback.snd f p ≫ g) := inferInstance
    have : QuasiCompact ((V (ConnectedComponents.mk x)).ι ≫
        (pullback f p).normalization hY ≫ pullback.snd f p ≫ g) := inferInstance
    exact {}
  · have h1 : IsGrothendieckProjective
        ((V (ConnectedComponents.mk x)).ι ≫ (pullback f p).normalization hY) := by
      have hcl : IsClosedImmersion (V (ConnectedComponents.mk x)).ι := by
        refine IsClosedImmersion.of_isPreimmersion _ ?_
        rw [Scheme.Opens.range_ι, hV, connectedComponents_preimage_singleton]
        exact isClosed_connectedComponent
      have := hfin
      have : IsFinite ((V (ConnectedComponents.mk x)).ι ≫ (pullback f p).normalization hY) :=
        inferInstance
      exact Stacks.FiniteMorphismProjective.isProjective_of_isFinite _
    rw [← Category.assoc]
    exact h1.comp hs

end MMP

end
