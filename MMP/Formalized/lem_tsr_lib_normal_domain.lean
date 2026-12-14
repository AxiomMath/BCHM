module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-!
# A domain with normal spectrum is integrally closed

Let `B` be an integral domain such that `Spec B` is a normal scheme, i.e. every local ring
`𝒪_{Spec B, 𝔭} ≅ B_𝔭` is an integrally closed domain. Then `B` is integrally closed in the
fraction field of `B`: a domain is integrally closed whenever every localization of it at a
maximal ideal is integrally closed.

## Main results

* `isIntegrallyClosed_of_isNormal_spec`: if `B` is a domain and `Spec B` is normal, then `B` is
  integrally closed.

## Implementation notes

No finiteness hypothesis is placed on `B`. Normality of `Spec B` is `AlgebraicGeometry.IsNormal`,
and integral closedness of `B` in its fraction field is `IsIntegrallyClosed`.

## References

* [The Stacks Project, Tag 033I][stacks-project]
* [The Stacks Project, Tag 00GY][stacks-project]
-/

universe u

open AlgebraicGeometry

namespace MMP

/-- If `B` is an integral domain whose spectrum is a normal scheme, then `B` is integrally closed
in its fraction field. -/
@[mmp "lem_tsr_lib_normal_domain"]
public theorem isIntegrallyClosed_of_isNormal_spec (B : Type u) [CommRing B] [IsDomain B]
    [IsNormal (Spec (.of B))] : IsIntegrallyClosed B := by
  refine IsIntegrallyClosed.of_localization_maximal fun p _ _ => ?_
  have h := IsNormal.stalk_normal (X := Spec (.of B)) ⟨p, inferInstance⟩
  exact @IsIntegrallyClosed.of_equiv _ _ _ _
    (StructureSheaf.stalkIso B ⟨p, inferInstance⟩).toRingEquiv.symm h

end MMP
