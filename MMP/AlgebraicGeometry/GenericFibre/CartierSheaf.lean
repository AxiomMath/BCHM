module
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.Formalized.lem_bpr_generic_fibre_coefficients

/-!
# The divisorial sheaf of the restriction of a Cartier divisor to the generic fibre

Let `π : X ⟶ U` be a morphism from a Noetherian normal scheme to an integral scheme, let `η` be
the generic point of `U`, and let `j : X_η ⟶ X` be the inclusion of the generic fibre
`X_η = π.fiber η`. If `L` is a Cartier divisor on `X`, then `j^♮ L` is a Cartier divisor on `X_η`
(`IsCartier.restrictAlong_fiberι_genericPoint`), and its divisorial sheaf is the pull-back of that
of `L`: `𝒪_{X_η}(j^♮ L) ≅ j^* 𝒪_X(L)`.

## Main results

* `IsCartier.nonempty_divisorialSheaf_restrictAlong_fiberι_iso`: `𝒪_{X_η}(j^♮ L) ≅ j^* 𝒪_X(L)` for
  a Cartier divisor `L` on `X`.

## Implementation notes

In [BCHM], §3.1, `π` is a dominant projective morphism from a normal complex variety to a variety.
As in `IsCartier.restrictAlong_fiberι_genericPoint`, only the hypotheses that the definitions need
are kept: `X` is a quasi-compact, locally Noetherian normal scheme, `U` is integral, and the
generic fibre is Noetherian, normal and irreducible with `j` dominant. All of these hold in the
setting of [BCHM], §3.1. The isomorphism is stated as the existence of an isomorphism of
`𝒪_{X_η}`-modules.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori.Divisor

open MMP.Mori MMP.Positivity

/-- The image of an irreducible space under a dominant morphism is irreducible. -/
private theorem irreducibleSpace_of_isDominant' {A B : Scheme.{u}} (f : A ⟶ B) [IsDominant f]
    [IrreducibleSpace A] : IrreducibleSpace B := by
  rw [irreducibleSpace_def]
  have h : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ A).image _ f.continuous.continuousOn
  have := h.closure
  rwa [f.denseRange.closure_range] at this

/-- Let `j : X_η ⟶ X` be the generic fibre of `π : X ⟶ U`. For a Cartier divisor `L` on `X`, the
divisorial sheaf of the restriction `j^♮ L` is isomorphic to the pull-back `j^* 𝒪_X(L)`. -/
@[mmp "lem_bpr_generic_fibre_cartier_sheaf"]
public theorem IsCartier.nonempty_divisorialSheaf_restrictAlong_fiberι_iso {X U : Scheme.{u}}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral U] (π : X ⟶ U)
    [IsNoetherian (π.fiber (genericPoint U))] [IsNormal (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {L : Divisor X} (hL : L.IsCartier) :
    Nonempty (divisorialSheaf (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) L) ≅
      (Scheme.Modules.pullback (π.fiberι (genericPoint U))).obj L.divisorialSheaf) := by
  classical
  haveI : IrreducibleSpace X := irreducibleSpace_of_isDominant' (π.fiberι (genericPoint U))
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have hB : ∀ Z, π.fiberι (genericPoint U) (componentGenericPoint _ Z) ∉ L.supp :=
    MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant _ L
  have heq : L.restrictAlong (π.fiberι (genericPoint U)) = L.pullback hL hB := by
    ext Q
    have hc : Order.coheight (π.fiberι (genericPoint U) Q.genericPoint) = 1 := by
      rw [coheight_fiberι_genericPoint]; exact Q.coheight_genericPoint
    rw [DivisorWithCoeffs.restrictAlong, DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe,
      dif_pos hc]
    set P : MMP.Mori.PrimeDivisor X := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc
    have hP : π.fiberι (genericPoint U) Q.genericPoint = P.genericPoint :=
      (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc).symm
    haveI := isIso_stalkMap_fiberι_genericPoint' π Q.genericPoint
    symm
    have h := Divisor.isPullback_pullback (f := π.fiberι (genericPoint U)) hL hB
    obtain ⟨W, hyW, φ, hφ⟩ := hL P.genericPoint
    have hPW : (P.support ∩ (W : Set X)).Nonempty :=
      ⟨P.genericPoint, PrimeDivisor.genericPoint_mem_support' P, hyW⟩
    have hE : (Q.support ∩ ((π.fiberι (genericPoint U) ⁻¹ᵁ W : Opens _) : Set _)).Nonempty :=
      ⟨Q.genericPoint, PrimeDivisor.genericPoint_mem_support' Q, by
        change π.fiberι _ Q.genericPoint ∈ W
        rw [hP]; exact hyW⟩
    rw [h W φ hφ Q hE, hφ P hPW]
    have hZ := Q.map_componentGenericPoint_mem (π.fiberι (genericPoint U)) hE
    have hW := mem_pointComponent
      (π.fiberι (genericPoint U) (componentGenericPoint _ Q.component))
    obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZ (hB _) hW
    rw [pullbackComponent_eq hB hφ hZ hW a ha]
    have hsubF : Subsingleton (irreducibleComponents (π.fiber (genericPoint U))) := by
      rw [irreducibleComponents_eq_singleton]
      infer_instance
    have hsubX : Subsingleton (irreducibleComponents X) := by
      rw [irreducibleComponents_eq_singleton]
      infer_instance
    have hord : ∀ u : ((π.fiber (genericPoint U)).presheaf.stalk
        (componentGenericPoint _ Q.component))ˣ,
        Q.ordUnit u = (π.fiber (genericPoint U)).ord
          ((componentToFunctionField Q.component).hom u) Q.genericPoint := by
      intro u
      let v : ∀ Z : irreducibleComponents (π.fiber (genericPoint U)),
          ((π.fiber (genericPoint U)).presheaf.stalk (componentGenericPoint _ Z))ˣ :=
        fun Z => (Subsingleton.elim Q.component Z) ▸ u
      let ψ : (RationalFunctions (π.fiber (genericPoint U)))ˣ :=
        (RationalFunctions.unitsEquiv _).symm v
      have h1 : Units.map (RationalFunctions.component _ Q.component).toMonoidHom ψ = u :=
        congrFun ((RationalFunctions.unitsEquiv _).apply_symm_apply v) Q.component
      rw [← h1, ← PrimeDivisor.ord_eq_ordUnit,
        MMP.Positivity.ord_eq_ord_componentToFunctionField]
      rfl
    rw [hord, MMP.Positivity.ord_eq_ord_componentToFunctionField]
    have hPW' : P.component = pointComponent
        (π.fiberι (genericPoint U) (componentGenericPoint _ Q.component)) :=
      Subsingleton.elim _ _
    rw [hPW', ← ha]
    change Scheme.ord ((componentToFunctionField Q.component).hom
      (((π.fiberι (genericPoint U)).stalkMap (componentGenericPoint _ Q.component)).hom ↑a))
        Q.genericPoint = _
    have hkey : (componentToFunctionField Q.component).hom
        (((π.fiberι (genericPoint U)).stalkMap (componentGenericPoint _ Q.component)).hom ↑a) =
        functionFieldMap (π.fiberι (genericPoint U)) ((componentToFunctionField _).hom
          ((stalkToRationalFunctions X hW).hom ↑a)) := by
      unfold functionFieldMap
      rw [CommRingCat.hom_comp, RingHom.comp_apply,
        show (componentToFunctionField Q.component) =
          (π.fiber (genericPoint U)).presheaf.stalkSpecializes _ from rfl,
        ← Scheme.Hom.stalkSpecializes_stalkMap_apply]
      congr 1
      simp only [TopCat.Presheaf.stalkCongr_hom, stalkToRationalFunctions]
      change _ = (X.presheaf.stalkSpecializes _).hom ((X.presheaf.stalkSpecializes _).hom
        ((X.presheaf.stalkSpecializes _).hom _))
      rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
      erw [TopCat.Presheaf.stalkSpecializes_comp_apply]
    rw [hkey]
    exact MMP.Positivity.ord_functionFieldMap_of_isIso _ Q P hP _
  rw [heq]
  exact Divisor.nonempty_divisorialSheaf_pullback_iso hL (π.fiberι (genericPoint U)) hB

end MMP.Mori.Divisor
