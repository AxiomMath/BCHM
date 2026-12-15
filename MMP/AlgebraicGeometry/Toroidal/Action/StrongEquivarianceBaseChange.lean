module
public import Mathlib
public import MMP.Attr

/-!
# Strong equivariance is preserved by base change

Let a group `H` act by ring automorphisms on commutative rings `Ã` and `A`, and hence on the
affine schemes `X̃ = Spec Ã` and `X = Spec A`; write `X̃/H = Spec Ã^H` and `X/H = Spec A^H`. Let
`φ : A →+* Ã` be an `H`-equivariant ring map with `ξ = Spec φ : X̃ ⟶ X`, and let `c : X'' ⟶ X` be
an `H`-equivariant morphism from a scheme `X''` with an `H`-action. Call `ξ` *strongly
equivariant* if the morphism `X̃ ⟶ X̃/H ×_{X/H} X` with components the quotient map `X̃ ⟶ X̃/H`
and `ξ` is an isomorphism. If `ξ` is strongly equivariant, then the morphism
`X̃ ×_X X'' ⟶ X̃/H ×_{X/H} X''` given by the quotient map `X̃ ⟶ X̃/H` and the identity of `X''`
is an isomorphism, and it intertwines the action of `H` on both factors of `X̃ ×_X X''` with the
action of `H` on the factor `X''` of `X̃/H ×_{X/H} X''`.

## Main results

* `isIso_pullbackMap_spec_fixedPoints`: if `ξ` is strongly equivariant, then the morphism
  `X̃ ×_X X'' ⟶ X̃/H ×_{X/H} X''` induced by the quotient map `X̃ ⟶ X̃/H` and the identity of `X''`
  is an isomorphism intertwining the action of `H` on both factors of `X̃ ×_X X''` with the action
  of `H` on the factor `X''` of `X̃/H ×_{X/H} X''`.

## Implementation notes

* The invariant rings `Ã^H`, `A^H` are `FixedPoints.subring Ã H`, `FixedPoints.subring A H`, and
  the quotient maps `X̃ ⟶ X̃/H`, `X ⟶ X/H` are `Spec` of the subring inclusions. The map
  `X̃/H ⟶ X/H` is `Spec` of the restriction of `φ` to invariants.
* An element `h ∈ H` acts on `Spec A` by `Spec` of the ring automorphism `a ↦ h⁻¹ • a`, which
  defines a left action of `H` on `Spec A`. The action on `X''` is a group homomorphism
  `ρ : H →* Aut X''`, and `c` is equivariant when `ρ h ≫ c = c ≫ Spec (h⁻¹ • ·)` for every `h`.
* `isIso_pullbackMap_spec_fixedPoints` holds for an arbitrary group `H`, not necessarily finite,
  acting on arbitrary commutative rings `Ã`, `A`, which need not be of finite type over a field.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- **Strong equivariance is preserved by base change.** Let `H` act on commutative rings `Ã`, `A`,
let `φ : A →+* Ã` be `H`-equivariant, and suppose that the morphism
`Spec Ã ⟶ Spec Ã^H ×_{Spec A^H} Spec A` with components `Spec` of the inclusion `Ã^H → Ã` and
`Spec φ` is an isomorphism. Then for every `H`-equivariant morphism `c : X'' ⟶ Spec A` from a
scheme `X''` with an `H`-action `ρ`, the morphism
`Spec Ã ×_{Spec A} X'' ⟶ Spec Ã^H ×_{Spec A^H} X''` induced by `Spec` of the inclusion `Ã^H → Ã`
and the identity of `X''` is an isomorphism, and it intertwines the action of `H` on
`Spec Ã ×_{Spec A} X''` by `Spec (h⁻¹ • ·)` on the first factor and `ρ h` on the second with the
action of `H` by `ρ h` on the factor `X''` of `Spec Ã^H ×_{Spec A^H} X''`. -/
@[mmp "lem_tzn1_qt_strong_equivariance_base_change"]
public theorem isIso_pullbackMap_spec_fixedPoints {H : Type*} [Group H] {Ã A : Type u}
    [CommRing Ã] [CommRing A] [MulSemiringAction H Ã] [MulSemiringAction H A]
    (φ : A →+* Ã) (hφ : ∀ (h : H) (a : A), φ (h • a) = h • φ a)
    (hξ : IsIso (pullback.lift
      (Spec.map (CommRingCat.ofHom (FixedPoints.subring Ã H).subtype))
      (Spec.map (CommRingCat.ofHom φ))
      (by rw [← Spec.map_comp, ← Spec.map_comp]; rfl) :
      Spec (.of Ã) ⟶ pullback
        (Spec.map (CommRingCat.ofHom (φ.restrict (FixedPoints.subring A H)
          (FixedPoints.subring Ã H) (fun a ha h ↦ by rw [← hφ, ha h]))))
        (Spec.map (CommRingCat.ofHom (FixedPoints.subring A H).subtype))))
    {X'' : Scheme.{u}} (ρ : H →* Aut X'') (c : X'' ⟶ Spec (.of A))
    (hc : ∀ h : H, (ρ h).asIso.hom ≫ c =
      c ≫ Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom H A h⁻¹))) :
    let φH : FixedPoints.subring A H →+* FixedPoints.subring Ã H :=
      φ.restrict _ _ (fun a ha h ↦ by rw [← hφ, ha h])
    let Φ := pullback.map (Spec.map (CommRingCat.ofHom φ)) c
      (Spec.map (CommRingCat.ofHom φH))
      (c ≫ Spec.map (CommRingCat.ofHom (FixedPoints.subring A H).subtype))
      (Spec.map (CommRingCat.ofHom (FixedPoints.subring Ã H).subtype)) (𝟙 X'')
      (Spec.map (CommRingCat.ofHom (FixedPoints.subring A H).subtype))
      (by rw [← Spec.map_comp, ← Spec.map_comp]; rfl) (by simp)
    IsIso Φ ∧ ∀ h : H,
      pullback.map (Spec.map (CommRingCat.ofHom φ)) c (Spec.map (CommRingCat.ofHom φ)) c
        (Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom H Ã h⁻¹))) (ρ h).asIso.hom
        (Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom H A h⁻¹)))
        (by rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; ext a; simp [hφ]) (hc h).symm ≫ Φ =
      Φ ≫ pullback.map (Spec.map (CommRingCat.ofHom φH))
        (c ≫ Spec.map (CommRingCat.ofHom (FixedPoints.subring A H).subtype))
        (Spec.map (CommRingCat.ofHom φH))
        (c ≫ Spec.map (CommRingCat.ofHom (FixedPoints.subring A H).subtype))
        (𝟙 _) (ρ h).asIso.hom (𝟙 _) (by simp)
        (by
          rw [Category.comp_id, reassoc_of% (hc h), ← Spec.map_comp]
          congr 2; ext x; exact (x.2 h⁻¹).symm) := by
  intro φH Φ
  have hsq : IsPullback (Spec.map (CommRingCat.ofHom (FixedPoints.subring Ã H).subtype))
      (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom φH))
      (Spec.map (CommRingCat.ofHom (FixedPoints.subring A H).subtype)) := by
    refine IsPullback.of_iso_pullback ⟨by rw [← Spec.map_comp, ← Spec.map_comp]; rfl⟩
      (@asIso _ _ _ _ _ hξ) ?_ ?_
    all_goals simp
  have hP := IsPullback.paste_horiz
    (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom φ)) c) hsq
  have hΦ : Φ = hP.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · simp [Φ]
    · simp [Φ]
  refine ⟨hΦ ▸ inferInstance, fun h => ?_⟩
  refine pullback.hom_ext ?_ ?_
  · simp [Φ, pullback.map]
    rw [← Spec.map_comp]
    congr 3; ext x; exact x.2 h⁻¹
  · simp [Φ, pullback.map]

end MMP
