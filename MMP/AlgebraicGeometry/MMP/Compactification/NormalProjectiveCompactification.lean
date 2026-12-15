module
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.FreeTower.IntegralModel
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjectiveOverAmpleBase
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety

/-!
# Normal projective compactification of a normal quasi-projective variety

Let `U` be a normal quasi-projective variety over a field `k`. An immersion `U ⟶ ℙᴺ_k` identifies
`U` with an open subscheme of its closure `Ū₀`, a projective variety; the normalization
`Ū ⟶ Ū₀` is finite, hence projective, and is an isomorphism over the normal open `U`. So `U` is
an open subscheme of the normal projective variety `Ū`.

## Main results

* `exists_normal_projective_compactification`: a normal quasi-projective variety `U` over `k`
  admits an open immersion `ι : U ⟶ Ū` over `k` into a normal projective variety `Ū`.

## Implementation notes

Varieties are schemes with a structure morphism to `Spec k`, and the open immersion is one of
`k`-schemes: `ι ≫ sUbar = sU`. Normality of `U` is the scheme-theoretic
`AlgebraicGeometry.IsNormal`, which together with `Mori.IsQuasiProjectiveVariety k sU` is
`Mori.IsNormalVariety k sU` plus quasi-projectivity. [BCHM10] works over `ℂ`; the argument uses
only that varieties over a field are Nagata, so the field is a parameter here.

## References

* [BCHM10, §3.1]
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- **Normal projective compactification.** A normal quasi-projective variety `U` over a field `k`
has an open immersion `ι : U ⟶ Ū` of `k`-schemes into a normal projective variety `Ū`. -/
@[mmp "lem_bqp_compactify_base"]
public theorem exists_normal_projective_compactification {k : Type u} [Field k] {U : Scheme.{u}}
    (sU : U ⟶ Spec (.of k)) (hU : Mori.IsQuasiProjectiveVariety k sU) [IsNormal U] :
    ∃ (Ubar : Scheme.{u}) (sUbar : Ubar ⟶ Spec (.of k)) (ι : U ⟶ Ubar),
      Mori.IsNormalVariety k sUbar ∧ Mori.IsProjectiveVariety k sUbar ∧
      IsOpenImmersion ι ∧ ι ≫ sUbar = sU := by
  obtain ⟨hUv, hqp⟩ := (isQuasiProjectiveVariety_iff k sU).mp hU
  have : IsIntegral U := hUv.toIsIntegral
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  obtain ⟨n, i, hi, hiqc, hip⟩ := isHQuasiProjective_of_isQuasiProjective sU
    (Stacks.Ample.unitModule (Spec (.of k)))
    (Stacks.Ample.isAmple_unitModule_of_isAffine (Spec (.of k))) hqp
  have : IsImmersion i := hi
  have : QuasiCompact i := hiqc
  set π := projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k) with hπ
  have hπp : IsProjectiveMorphism π := ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩
  have : IsProper π := isProper_of_isProjectiveMorphism π hπp
  have hNagata : IsNagataScheme (projectiveSpaceOver n (Spec (.of k))) :=
    isNagataScheme_of_locallyOfFiniteType_over_field k π
  have hfin : IsFinite i.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType i hNagata
  have hcomp : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite :=
    fun V hV => by
      have : IsNoetherian V :=
        { toIsLocallyNoetherian := inferInstance
          toCompactSpace := isCompact_iff_compactSpace.mp hV }
      exact finite_irreducibleComponents_of_isNoetherian
  have hproj : IsProjective (i.fromNormalization ≫ π) :=
    (Stacks.FiniteMorphismProjective.isProjective_of_isFinite i.fromNormalization).comp
      hπp.isProjective
  have h2 : IsProjectiveMorphism (i.fromNormalization ≫ π) :=
    isProjectiveMorphism_of_isProjective _ (Stacks.Ample.unitModule (Spec (.of k)))
      (Stacks.Ample.isAmple_unitModule_of_isAffine (Spec (.of k))) hproj
  have hnorm : IsNormal i.normalization := isNormal_normalization i hcomp
  have : IsProper (i.fromNormalization ≫ π) := isProper_of_isProjectiveMorphism _ h2
  have hv : AlgebraicGeometry.IsVariety k (i.fromNormalization ≫ π) := { }
  refine ⟨i.normalization, i.fromNormalization ≫ π, i.toNormalization, ⟨hv, hnorm⟩,
    (Mori.isProjectiveVariety_iff _ _).mpr ⟨hv, h2⟩, inferInstance, ?_⟩
  rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hip]

end MMP
