module

public import Mathlib.AlgebraicGeometry.Normalization
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

/-!
# The normalization of a birational morphism onto a normal scheme

Let `u : V ⟶ X` be a quasi-compact, quasi-separated, dominant morphism of integral schemes with
`X` normal, inducing an isomorphism of function fields `K(X) ≅ K(V)`. Then the relative
normalization `X'` of `X` in `V` is `X` itself: over an affine open `U = Spec A` of `X`, the ring
`Γ(V, u⁻¹ U)` embeds into `K(V) ≅ K(X) = Frac A`, so its elements integral over `A` lie in `A`,
as `A` is integrally closed.

## Main results

* `AlgebraicGeometry.germ_app_eq_functionFieldMap`: for a dominant morphism `f : Y ⟶ X` of
  integral schemes, the germ at the generic point of `Y` of `f^♯ a` is the image of the rational
  function of `a` under `f^* : K(X) → K(Y)`.
* `AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_of_bijective_functionFieldMap`: the
  normalization `X'` of a normal integral scheme `X` in an integral scheme `V` with the same
  function field is isomorphic to `X`.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

/-- Let `A` be an integrally closed domain with fraction field `K`, and `B` an `A`-algebra
embedding into a ring `L ≅ K` compatibly with `A`. Then `A` is its own integral closure in `B`. -/
private theorem IsIntegrallyClosed.bijective_algebraMap_integralClosure {A B K L : Type*}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [Algebra A B] [Field K]
    [Algebra A K] [IsFractionRing A K] [CommRing L] (ψ : K →+* L) (hψ : Function.Bijective ψ)
    (φ : B →+* L) (hφ : Function.Injective φ)
    (h : ∀ a, φ (algebraMap A B a) = ψ (algebraMap A K a)) :
    Function.Bijective (algebraMap A (integralClosure A B)) := by
  have hAB : Function.Injective (algebraMap A B) := fun a b hab ↦
    IsFractionRing.injective A K <| hψ.1 <| by rw [← h, ← h, hab]
  refine ⟨fun a b hab ↦ hAB (congrArg Subtype.val hab), fun x ↦ ?_⟩
  obtain ⟨p, hp, hpx⟩ := x.2
  obtain ⟨c, hc⟩ := hψ.2 (φ x.1)
  have hcomp : φ.comp (algebraMap A B) = ψ.comp (algebraMap A K) := RingHom.ext h
  have hint : IsIntegral A c := by
    refine ⟨p, hp, hψ.1 ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp, hc, ← Polynomial.hom_eval₂, hpx, map_zero]
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨a, Subtype.ext (hφ ?_)⟩
  change φ (algebraMap A B a) = φ x.1
  rw [h, ha, hc]

namespace AlgebraicGeometry

/-- For a dominant morphism `f : Y ⟶ X` of integral schemes and `a ∈ Γ(X, U)`, the germ of
`f^♯ a` at the generic point of `Y` is the image of the rational function of `a` under
`f^* : K(X) → K(Y)`. -/
theorem germ_app_eq_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (U : X.Opens) [Nonempty U] (hη : genericPoint Y ∈ f ⁻¹ᵁ U)
    (a : Γ(X, U)) :
    (Y.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Y) hη).hom (f.app U a) =
      functionFieldMap f (X.germToFunctionField U a) := by
  have key : X.germToFunctionField U ≫ (X.presheaf.stalkCongr
      (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
      f.stalkMap (genericPoint Y) = f.app U ≫ Y.presheaf.germ (f ⁻¹ᵁ U) (genericPoint Y) hη := by
    rw [Scheme.germToFunctionField, TopCat.Presheaf.stalkCongr_hom]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [Scheme.Hom.germ_stalkMap]
  exact congr($(key.symm).hom a)

/-- Let `u : V ⟶ X` be a quasi-compact, quasi-separated, dominant morphism of integral schemes
with `X` normal. If `u` induces an isomorphism of function fields, then the morphism
`u.fromNormalization` from the normalization of `X` in `V` to `X` is an isomorphism. -/
theorem Scheme.Hom.isIso_fromNormalization_of_bijective_functionFieldMap {V X : Scheme.{u}}
    [IsIntegral V] [IsIntegral X] [IsNormal X] (u : V ⟶ X) [QuasiCompact u] [QuasiSeparated u]
    [IsDominant u] (hψ : Function.Bijective (functionFieldMap u)) :
    IsIso u.fromNormalization := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun x ↦ ?_
  obtain ⟨_, ⟨U, hU', rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨U, hxU, ?_⟩
  change IsIso _
  rw [isIso_morphismRestrict_iff_isIso_app _ hU', Scheme.Hom.fromNormalization_app _ hU']
  let := (u.app U).hom.toAlgebra
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hηV : genericPoint V ∈ u ⁻¹ᵁ U :=
    show u (genericPoint V) ∈ U by
      rw [map_genericPoint_of_isDominant u]
      exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hxU⟩
  have : Nonempty (u ⁻¹ᵁ U) := ⟨⟨_, hηV⟩⟩
  have : IsIntegrallyClosed Γ(X, U) :=
    (isNormal_iff_forall_affineOpen_normal X).mp ‹_› ⟨U, hU'⟩ ‹_›
  have := functionField_isFractionRing_of_isAffineOpen X U hU'
  have hbij := IsIntegrallyClosed.bijective_algebraMap_integralClosure (A := Γ(X, U))
    (B := Γ(V, u ⁻¹ᵁ U)) (K := X.functionField) (functionFieldMap u) hψ
    (V.germToFunctionField (u ⁻¹ᵁ U)).hom (germ_injective_of_isIntegral V _ hηV)
    (germ_app_eq_functionFieldMap u U hηV)
  have : IsIso (CommRingCat.ofHom (algebraMap Γ(X, U) (integralClosure Γ(X, U) Γ(V, u ⁻¹ᵁ U)))) :=
    (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
  infer_instance

end AlgebraicGeometry
