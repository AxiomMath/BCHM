module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpReduction

/-!
# Normalization of a variety

Every variety $V$ over a field $k$ has a normalization: a finite birational morphism
$\nu : V^\nu \to V$ from a normal variety $V^\nu$. Over every open $V_0 \subseteq V$ that is a
normal scheme, $\nu$ restricts to an isomorphism $\nu^{-1}(V_0) \to V_0$. A finite morphism is
projective, hence $\nu$ is projective, and $V^\nu$ is projective over $k$ whenever $V$ is
projective over $k$.

## Main results

* `exists_normalization_of_isVariety`: a variety $V$ over $k$ admits a finite, birational,
  projective morphism $\nu : V^\nu \to V$ from a normal variety, an isomorphism over every
  normal open of $V$, with $V^\nu$ projective over $k$ whenever $V$ is projective over $k$.

## Implementation notes

The result holds over an arbitrary field, as every scheme of finite type over a field is Nagata.
A variety over $k$ is a scheme together with its structure morphism to $\operatorname{Spec} k$,
and the normalization is a variety over $k$ through the composite of the normalization morphism
with that structure morphism. Being an isomorphism over an open subscheme is stated with
`AlgebraicGeometry.morphismRestrict`, and projectivity of a morphism is `IsGrothendieckProjective`.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- A proper morphism of integral schemes, locally of finite type, which is birational in the
sense of [Stacks, Tag 01RO] is birational in the sense of rational maps: it is an isomorphism
over a dense open of the target. -/
private theorem isBirationalMorphism_of_isBirational_of_isProper {Y X : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsProper f]
    (hf : IsBirational f) : Mori.IsBirationalMorphism f := by
  haveI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V, hV, hiso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational f hf
    (Or.inl inferInstance) (Or.inl ⟨inferInstance, inferInstance⟩)
  obtain ⟨x, hx⟩ := hV.nonempty
  obtain ⟨y, rfl⟩ := surjective_of_isProper_of_isBirational f hf x
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE f (f ⁻¹ᵁ V) V ⟨y, hx⟩ ⟨_, hx⟩ le_rfl ?_
  rwa [Scheme.Hom.resLE_eq_morphismRestrict]

/-- **Normalization of a variety.** A variety `V` over a field `k` has a normal variety `Vν`
(over `k` via `ν ≫ sV`) and a finite birational morphism `ν : Vν ⟶ V` which is an isomorphism
`ν⁻¹(V₀) ⟶ V₀` over every open `V₀ ⊆ V` that is a normal scheme; `ν` is projective, and `Vν` is
projective over `k` if `V` is. -/
@[mmp "lem_bqp_stacks_normalization"]
public theorem exists_normalization_of_isVariety {k : Type u} [Field k] {V : Scheme.{u}}
    (sV : V ⟶ Spec (.of k)) (hV : Mori.IsVariety k sV) :
    ∃ (Vν : Scheme.{u}) (ν : Vν ⟶ V),
      Mori.IsNormalVariety k (ν ≫ sV) ∧ IsFinite ν ∧ Mori.IsBirationalMorphism ν ∧
      (∀ V₀ : V.Opens, IsNormal (V₀ : Scheme.{u}) → IsIso (ν ∣_ V₀)) ∧
      IsGrothendieckProjective ν ∧
      (Mori.IsProjectiveVariety k sV → Mori.IsProjectiveVariety k (ν ≫ sV)) := by
  haveI : AlgebraicGeometry.IsVariety k sV := hV
  haveI : IsIntegral V := hV.toIsIntegral
  have hX := finite_irreducibleComponents_of_locallyOfFiniteType k sV
  haveI : IsFinite (normalizationOverField k sV) := isFinite_normalizationOverField k sV
  haveI hvar : AlgebraicGeometry.IsVariety k (normalizationOverField k sV ≫ sV) :=
    isVariety_normalizationOverField k sV
  haveI : IsIntegral (normalizationSchemeOverField k sV) := hvar.toIsIntegral
  have hbir : IsBirational (normalizationOverField k sV) := Scheme.isBirational_normalization V hX
  refine ⟨_, normalizationOverField k sV, ⟨hvar, Scheme.isNormal_normalizationScheme V hX⟩,
    inferInstance, isBirationalMorphism_of_isBirational_of_isProper _ hbir, ?_,
    Stacks.FiniteMorphismProjective.isProjective_of_isFinite _, ?_⟩
  · intro V₀ hV₀
    exact Scheme.isIso_normalization_restrict_of_isNormal V hX V₀ hV₀
  · intro hP
    haveI : AlgebraicGeometry.IsProjectiveVariety k sV := hP
    refine ⟨(isProjective_iff_isProjectiveMorphism_of_isAffine _).1 ?_⟩
    exact isProjective_comp (Stacks.FiniteMorphismProjective.isProjective_of_isFinite _)
      ((isProjective_iff_isProjectiveMorphism_of_isAffine sV).2
        (AlgebraicGeometry.IsProjectiveVariety.isProjective (k := k) (f := sV)))

end MMP
