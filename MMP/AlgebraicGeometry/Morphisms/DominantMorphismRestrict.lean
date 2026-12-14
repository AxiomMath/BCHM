module

public import MMP.AlgebraicGeometry.Positivity.RestrictOpenBase

/-!
# Dominance and restriction over a dense open of the target

Let `f : X ⟶ Y` be a morphism of schemes and `V ⊆ Y` an open subset, with restriction
`f ∣_ V : f⁻¹(V) ⟶ V`. Dominance is local on the target, so `f ∣_ V` is dominant whenever `f` is
(`AlgebraicGeometry.IsDominant.morphismRestrict`). Conversely, if `V` is dense in `Y` and `f ∣_ V`
is dominant, then `f` is dominant: the image of `f` contains that of `f ∣_ V`, which is dense in
`V`, hence in `Y`. For an irreducible `Y`, every nonempty open is dense, so dominance of `f` can
be tested over any nonempty open of the target.

## Main results

* `AlgebraicGeometry.IsDominant.of_morphismRestrict`: if `V` is dense and `f ∣_ V` is dominant,
  then `f` is dominant.
* `AlgebraicGeometry.isDominant_morphismRestrict_iff`: over a dense open `V`, `f ∣_ V` is
  dominant if and only if `f` is.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

/-- A morphism whose restriction over a dense open `V` of the target is dominant is dominant:
`f ∣_ V` followed by the dominant inclusion of `V` factors through `f`. -/
theorem IsDominant.of_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens}
    (hV : Dense (V : Set Y)) [IsDominant (f ∣_ V)] : IsDominant f := by
  have : IsDominant V.ι := Opens.isDominant_ι hV
  have : IsDominant ((f ⁻¹ᵁ V).ι ≫ f) := morphismRestrict_ι f V ▸ inferInstance
  exact .of_comp (f ⁻¹ᵁ V).ι f

/-- Over a dense open `V` of the target, the restriction `f ∣_ V` is dominant if and only if `f`
is. -/
theorem isDominant_morphismRestrict_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens}
    (hV : Dense (V : Set Y)) : IsDominant (f ∣_ V) ↔ IsDominant f :=
  ⟨fun _ ↦ .of_morphismRestrict f hV, fun _ ↦ inferInstance⟩

end AlgebraicGeometry

/-- A morphism to an irreducible scheme is dominant iff its restriction over an open of the target
with nonempty preimage is. -/
@[deprecated AlgebraicGeometry.isDominant_morphismRestrict_iff (since := "2026-11-28")]
theorem Helpers_lem_bqp_restrict_big.isDominant_morphismRestrict_iff {X U : Scheme.{u}}
    [IrreducibleSpace U] (π : X ⟶ U) (V : U.Opens) [Nonempty (π ⁻¹ᵁ V)] :
    IsDominant (π ∣_ V) ↔ IsDominant π :=
  AlgebraicGeometry.isDominant_morphismRestrict_iff π <|
    V.isOpen.dense ⟨_, (Classical.arbitrary (π ⁻¹ᵁ V)).2⟩
