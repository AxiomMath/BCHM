module

public import MMP.Formalized.lem_bfd_stacks_projective_composition

/-!
# Varieties projective over a projective variety

Let `U` be a projective variety over a field `k` and `π : X ⟶ U` a projective morphism of
`k`-schemes from an integral scheme `X`. Then `X` is a projective variety over `k`: the composite
`X ⟶ U ⟶ Spec k` of projective morphisms is projective, since `Spec k` is quasi-compact and
quasi-separated, and over the affine base `Spec k` projectivity in the sense of EGA II agrees with
the existence of a closed immersion into some `ℙⁿ_k`.

## Main results

* `IsProjectiveVariety.of_isProjective`: if `sU : U ⟶ Spec k` is a projective variety, `X` is
  integral and `π : X ⟶ U` is projective with `π ≫ sU = sX`, then `sX` is a projective variety.

## Implementation notes

Projectivity of `π` is `AlgebraicGeometry.IsProjective` (a closed immersion into the projective
bundle of a quasi-coherent module of finite type, [Stacks, Tag 01W8]), while a projective variety
asks for a closed immersion into some `ℙⁿ_k`.

The field `k` is arbitrary, and only the integrality of `X` is assumed: separatedness and finite
type over `k` follow from projectivity of the composite.

## References

* [Stacks, Tag 0C4P]
* [Stacks, Tag 0B45]
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Mori

/-- A scheme projective over a projective variety is a projective variety: if
`sU : U ⟶ Spec k` is a projective variety, `X` is integral and `π : X ⟶ U` is projective with
`π ≫ sU = sX`, then `sX : X ⟶ Spec k` is a projective variety. -/
@[mmp "lem_bfd_projective_over_projective"]
public theorem IsProjectiveVariety.of_isProjective {k : Type u} [Field k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} (hU : IsProjectiveVariety k sU)
    [IsIntegral X] {π : X ⟶ U} (hπ : IsProjective π) (h : π ≫ sU = sX) :
    IsProjectiveVariety k sX := by
  subst h
  have hsU : IsProjective sU :=
    (isProjective_iff_isProjectiveMorphism_of_isAffine sU).2 hU.isProjective
  have hc : IsProjective (π ≫ sU) := MMP.isProjective_comp hπ hsU
  have hm : IsProjectiveMorphism (π ≫ sU) :=
    (isProjective_iff_isProjectiveMorphism_of_isAffine _).1 hc
  obtain ⟨n, i, hi, hie⟩ := hm
  have hv : IsVariety k (π ≫ sU) :=
    @IsVariety.mk k _ X _ inferInstance hc.isSeparated (by rw [← hie]; infer_instance)
      (by rw [← hie]; infer_instance)
  exact (AlgebraicGeometry.isProjectiveVariety_iff k _).2 ⟨hv, ⟨n, i, hi, hie⟩⟩

end MMP.Mori
