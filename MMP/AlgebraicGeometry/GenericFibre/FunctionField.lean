module

public import MMP.Formalized.lem_bpr_generic_fibre_integral

/-!
# The generic fibre of a dominant morphism has the same function field

Let `π : X ⟶ U` be a dominant morphism from an integral scheme to an irreducible scheme, let `η`
be the generic point of `U` and let `j : X_η ⟶ X` be the projection from the generic fibre
`X_η = X ×_U Spec κ(η)`, which is an integral scheme by
`Scheme.Hom.isIntegral_fiber_genericPoint`. Then `j` identifies the function field of `X_η` with
that of `X`: it sends the generic point `y₀` of `X_η` to the generic point `ξ_X` of `X`, and
the induced map of local rings `𝒪_{X, ξ_X} ⟶ 𝒪_{X_η, y₀}` is an isomorphism.

Affine-locally, over `Spec A ⊆ U` with minimal prime `𝔭` and `Spec B ⊆ X` above it, dominance
and integrality of `B` force `𝔭` to map to `0` in `B`, so `B ⊗_A κ(𝔭)` is the localization of
`B` at the image of `A ∖ 𝔭`, which has the same fraction field as `B`.

## Main results

* `Scheme.Hom.fiberι_genericPoint_eq_and_isIso_stalkMap`: `j y₀ = ξ_X` and the stalk map
  `𝒪_{X, j y₀} ⟶ 𝒪_{X_η, y₀}` is an isomorphism.

## Implementation notes

In [BCHM] the result is stated for a dominant morphism from a normal complex variety to a
variety. Normality of `X` is weakened to integrality, `U` is only assumed irreducible (so that
its generic point exists), and no base field is needed. The function field `ℂ(X) = 𝒪_{X, ξ_X}`
is the stalk at the generic point; the isomorphism is stated for the stalk map of `j` at `y₀`,
whose domain is the stalk of `X` at `j y₀`, which the first conjunct identifies with `ξ_X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

private theorem isIso_stalkMap_of_bijective_stalkClosedPointTo_comp {F X : Scheme.{u}} (j : F ⟶ X)
    {K : CommRingCat.{u}} [IsLocalRing K] (g : Spec K ⟶ F)
    (hF : IsField (F.presheaf.stalk (g (IsLocalRing.closedPoint K))))
    (h : Function.Bijective (Scheme.stalkClosedPointTo (g ≫ j))) :
    IsIso (j.stalkMap (g (IsLocalRing.closedPoint K))) := by
  rw [Scheme.stalkClosedPointTo_comp] at h
  have hinj : Function.Injective (Scheme.stalkClosedPointTo g).hom := by
    letI := hF.toField
    exact RingHom.injective _
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective ((Scheme.stalkClosedPointTo g).hom ∘ (j.stalkMap _).hom) at h
  refine ⟨?_, fun b => ?_⟩
  · exact h.1.of_comp
  · obtain ⟨a, ha⟩ := h.2 (Scheme.stalkClosedPointTo g b)
    exact ⟨a, hinj ha⟩

private theorem exists_comp_fromSpecResidueField_eq {U : Scheme.{u}} (K : Type u) [Field K]
    (f : Spec (.of K) ⟶ U) (y : U) (h : f (IsLocalRing.closedPoint K) = y) :
    ∃ k : Spec (.of K) ⟶ Spec (U.residueField y), k ≫ U.fromSpecResidueField y = f := by
  subst h
  exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K U f⟩

private theorem isIso_stalkMap_fiberι_of_isField {X U : Scheme.{u}} (π : X ⟶ U) (x : X)
    (η : U) (hη : π x = η) (hX : IsField (X.presheaf.stalk x))
    (z : π.fiber η) (hz : π.fiberι η z = x) (hF : IsField ((π.fiber η).presheaf.stalk z)) :
    IsIso ((π.fiberι η).stalkMap z) := by
  subst hη
  letI := hX.toField
  obtain ⟨k, hk⟩ := exists_comp_fromSpecResidueField_eq (X.presheaf.stalk x)
    (X.fromSpecStalk x ≫ π) (π x) (by
      show π (X.fromSpecStalk x _) = _
      rw [Scheme.fromSpecStalk_closedPoint])
  let g : Spec (X.presheaf.stalk x) ⟶ π.fiber (π x) :=
    Limits.pullback.lift (X.fromSpecStalk x) k hk.symm
  have hgj : g ≫ π.fiberι (π x) = X.fromSpecStalk x := Limits.pullback.lift_fst _ _ _
  have hgz : g (IsLocalRing.closedPoint (X.presheaf.stalk x)) = z := by
    apply (π.fiberι (π x)).isEmbedding.injective
    rw [hz]
    show (g ≫ π.fiberι (π x)) _ = _
    rw [hgj, Scheme.fromSpecStalk_closedPoint]
  subst hgz
  refine isIso_stalkMap_of_bijective_stalkClosedPointTo_comp (π.fiberι (π x)) g hF ?_
  rw [hgj, Scheme.stalkClosedPointTo_fromSpecStalk]
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

namespace MMP.Scheme.Hom

/-- The generic fibre `j : X_η ⟶ X` of a dominant morphism `π : X ⟶ U` from an integral scheme
to an irreducible scheme identifies function fields: `j` maps the generic point of `X_η` to the
generic point of `X`, and the induced map of stalks at these points is an isomorphism. -/
@[mmp "lem_bpr_generic_fibre_function_field"]
public theorem fiberι_genericPoint_eq_and_isIso_stalkMap {X U : Scheme.{u}} (π : X ⟶ U)
    [IsIntegral X] [IrreducibleSpace U] [IsDominant π] :
    haveI := isIntegral_fiber_genericPoint π
    π.fiberι (genericPoint U) (genericPoint (π.fiber (genericPoint U))) = genericPoint X ∧
      IsIso ((π.fiberι (genericPoint U)).stalkMap (genericPoint (π.fiber (genericPoint U)))) := by
  haveI := isIntegral_fiber_genericPoint π
  set η := genericPoint U
  set j := π.fiberι η
  have hξ : π (genericPoint X) = η := by
    have h1 : closure {π (genericPoint X)} = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      have hd : Dense (Set.range π) := IsDominant.denseRange (f := π)
      have : Set.range π ⊆ closure {π (genericPoint X)} := by
        rintro _ ⟨x, rfl⟩
        exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map π.continuous)
      calc Set.univ = closure (Set.range π) := hd.closure_eq.symm
        _ ⊆ closure (closure {π (genericPoint X)}) := closure_mono this
        _ = closure {π (genericPoint X)} := closure_closure
    exact (IsGenericPoint.eq (S := Set.univ) (x := π (genericPoint X)) h1 (genericPoint_spec U))
  have hmem : genericPoint X ∈ Set.range j := by
    rwa [Scheme.Hom.range_fiberι]
  obtain ⟨ξ', hξ'⟩ := hmem
  have hemb : Topology.IsEmbedding j := (π.fiberι _).isEmbedding
  have hgen : IsGenericPoint ξ' Set.univ := by
    show closure {ξ'} = Set.univ
    refine Set.eq_univ_of_forall fun y => ?_
    rw [← specializes_iff_mem_closure, ← hemb.isInducing.specializes_iff, hξ']
    exact genericPoint_specializes _
  have hy₀ : genericPoint (π.fiber η) = ξ' :=
    IsGenericPoint.eq (genericPoint_spec (π.fiber η)) hgen
  have h1 : j (genericPoint (π.fiber η)) = genericPoint X := by rw [hy₀, hξ']
  exact ⟨h1, isIso_stalkMap_fiberι_of_isField π (genericPoint X) η hξ
    (Field.toIsField (X.presheaf.stalk (genericPoint X))) _ h1 (Field.toIsField _)⟩

end MMP.Scheme.Hom

end
