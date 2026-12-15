module
public import MMP.Formalized.lem_tsr_lib_normalization_in_field

/-!
# The normalization of a variety in a finite field extension

Let `Z` be a variety over a field `k` and `L` a finite extension of its function field `K(Z)`.
The normalization `Z^L ⟶ Z` of `Z` in `L` (`Scheme.fromNormalizationIn Z L`) is a finite
surjective morphism, `Z^L` is a normal `k`-variety, and there is an isomorphism `K(Z^L) ≃+* L`
compatible with `K(Z) ⊆ L`, under which the sections of `Z^L` over the preimage of an affine open
`U ⊆ Z` are the integral closure of `𝒪_Z(U)` in `L`.

## Main results

* `Scheme.isFinite_surjective_isNormal_fromNormalizationIn`: the normalization of a variety in a
  finite extension of its function field is finite and surjective, from a normal variety with
  function field `L`.

## Implementation notes

`isFinite_surjective_isNormal_fromNormalizationIn` holds over an arbitrary field `k`, not only
over `ℂ`: a scheme of finite type over a field is Nagata, so finiteness needs no separability.
Normality of `Z` is not assumed, since `Z^L` is normal as the normalization of the normal scheme
`Spec L`. That `Z^L` is a normal variety with function field `L` is expressed by `IsNormal`
together with `Resolution.IsNormalizationInExtension`, which records that `Z^L` is a `k`-variety
through `Z^L ⟶ Z ⟶ Spec k` and that `ι : K(Z^L) ≃+* L` restricts to the inclusion `K(Z) ⊆ L`.

## References

* [Stacks Project, Tag 0AVK](https://stacks.math.columbia.edu/tag/0AVK)
* [Stacks Project, Tag 035L](https://stacks.math.columbia.edu/tag/035L)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Scheme

/-- **Normalization in a finite field extension.** Let `Z` be a variety over a field `k` and `L`
a finite extension of `K(Z)`. The normalization `Z^L ⟶ Z` of `Z` in `L` is finite and
surjective, `Z^L` is normal, and there is `ι : K(Z^L) ≃+* L` making `Z^L ⟶ Z` a normalization
of `Z` in `L`; in particular `Z^L` is a `k`-variety with function field `L` over `K(Z)`. -/
@[mmp "lem_msp_stacks_normalization_in_extension"]
public theorem isFinite_surjective_isNormal_fromNormalizationIn {k : Type u} [Field k]
    {Z : AlgebraicGeometry.Scheme.{u}} [IsIntegral Z] (sZ : Z ⟶ Spec (.of k)) [IsVariety k sZ]
    (L : Type u) [Field L] [Algebra Z.functionField L] [FiniteDimensional Z.functionField L] :
    IsFinite (fromNormalizationIn Z L) ∧ Function.Surjective (fromNormalizationIn Z L) ∧
      IsNormal (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
        Z.fromSpecStalk (genericPoint Z)).normalization ∧
      ∃ ι : (Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
          Z.fromSpecStalk (genericPoint Z)).normalization.functionField ≃+* L,
        MMP.Resolution.IsNormalizationInExtension (fromNormalizationIn Z L ≫ sZ) sZ L
          (fromNormalizationIn Z L) ι :=
  isFinite_and_isNormalizationInExtension_fromNormalizationIn sZ L

end MMP.Scheme
