module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Projective morphisms to a quasi-projective variety embed in `ℙᴹ × U`

Let `U` be a quasi-projective variety over a field `k` and `π : X ⟶ U` a projective morphism,
i.e. a closed immersion into the projective bundle `ℙ_U(ℰ)` of some quasi-coherent `𝒪_U`-module
`ℰ` of finite type followed by the bundle projection. Then there are `M ≥ 0` and a closed
immersion `i : X ⟶ ℙᴹ × U` with `i ≫ pr₂ = π`; that is, `π` is H-projective.

## Main results

* `isProjectiveMorphism_of_isGrothendieckProjective_of_isQuasiProjectiveVariety`: a projective
  morphism to a quasi-projective variety is a closed immersion into `ℙᴹ × U` over `U`.

## Implementation notes

The conclusion is `AlgebraicGeometry.IsProjectiveMorphism π`, which unfolds to the existence of
`M : ℕ` and a closed immersion `i : X ⟶ ℙᴹ_ℤ ×_ℤ U` with `i` followed by the second projection
equal to `π`. Over `Spec k` one has `ℙᴹ_k ×_k U ≅ ℙᴹ_ℤ ×_ℤ U` over `U`, so this is the product
`ℙᴹ_ℂ ×_ℂ U` of [BCHM10, §3.1], which works over `ℂ`; here the field `k` is a parameter.

## References

* [Stacks, Tag 0B45]
* [BCHM10, §3.1]
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- **Projective morphisms over a quasi-projective variety are H-projective.** If `U` is a
quasi-projective variety over `k` and `π : X ⟶ U` is projective, then for some `M` there is a
closed immersion `i : X ⟶ ℙᴹ × U` with `i ≫ pr₂ = π`. -/
@[mmp "lem_bqp_stacks_projective_embedding"]
public theorem isProjectiveMorphism_of_isGrothendieckProjective_of_isQuasiProjectiveVariety
    (k : Type u) [Field k] {X U : Scheme.{u}} (sU : U ⟶ Spec (.of k))
    (hU : Mori.IsQuasiProjectiveVariety k sU) (π : X ⟶ U) (hπ : IsGrothendieckProjective π) :
    IsProjectiveMorphism π := by
  have hAmple : HasAmpleInvertibleSheaf U :=
    (hasAmpleInvertibleSheaf_iff U).2
      (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sU
        ((isQuasiProjectiveVariety_iff k sU).1 hU).2)
  exact (isProjective_iff_isProjectiveMorphism_of_hasAmpleInvertibleSheaf π hAmple).1 hπ

end MMP
