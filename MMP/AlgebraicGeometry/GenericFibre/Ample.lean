module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.FiberSpace.NumericallyTrivialDescent
public import MMP.AlgebraicGeometry.MMP.Fourfold.AlgClosed.Continuation
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Positivity.Kleiman.RelativeCartier
public import MMP.AlgebraicGeometry.GenericFibre.Normal

/-!
# Relatively ample divisors restrict to ample divisors on the generic fibre

Let `π : X ⟶ U` be a morphism of schemes with `U` integral, let `η` be the generic point of `U`
and let `j : X_η ⟶ X` be the projection from the generic fibre `X_η = X ×_U Spec κ(η)`. If `X`
is normal and `L` is a `π`-ample Cartier divisor on `X`, then its restriction `j^♮ L` is an ample
Cartier divisor on `X_η`.

Since the local rings of `X_η` are local rings of `X`, every prime divisor `Q` of `X_η` maps to the
generic point of a prime divisor `P` of `X`, and the coefficient of `Q` in the pull-back `j^* L` of
the Cartier divisor `L` equals the coefficient of `P` in `L`, so `j^♮ L = j^* L` is Cartier with
`𝒪_{X_η}(j^♮ L) ≅ j^* 𝒪_X(L)`. The square formed by `j`, `X_η ⟶ Spec κ(η)`, `π` and
`Spec κ(η) ⟶ U` is cartesian and relative ampleness is stable under base change, so `j^* 𝒪_X(L)`
is ample relative to `X_η ⟶ Spec κ(η)`; as `Spec κ(η)` is affine, `j^* 𝒪_X(L)` is ample on `X_η`.

## Main results

* `IsRelativelyAmpleCartier.exists_isAmple_restrictAlong_fiberι`: the restriction of a `π`-ample
  Cartier divisor to the generic fibre of `π` is an ample Cartier divisor.

## Implementation notes

In [BCHM], `π` is a dominant projective morphism from a normal complex variety to a complex
variety. In place of projectivity, `exists_isAmple_restrictAlong_fiberι` assumes only that `π` is
quasi-compact, which suffices for relative ampleness to be stable under base change. The
restriction `j^♮` (`Mori.DivisorWithCoeffs.restrictAlong`) and Cartier and ample divisors on `X_η`
are defined when `X_η` is Noetherian and integral and `j` is dominant, and
`exists_isAmple_restrictAlong_fiberι` assumes as instance arguments that `X_η` is Noetherian and
integral and that `j` is dominant. For a dominant morphism of finite type from a variety, the
generic fibre `X_η` is an integral Noetherian scheme and `j` is dominant, since its image contains
the generic point of `X`. Normality of `X_η` follows from normality of `X`
(`Scheme.Hom.isNormal_fiber_genericPoint`). Dominance of `j` forces `π` to be dominant, so
dominance of `π` is not assumed separately.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Flips.IsRelativelyAmpleCartier

open MMP.Mori

attribute [local instance] MMP.Scheme.Hom.isNormal_fiber_genericPoint

open MMP.Positivity in
/-- The restriction `j^♮ L` of a `π`-ample Cartier divisor `L` to the generic fibre
`j : X_η ⟶ X` of `π : X ⟶ U` is an ample Cartier divisor on `X_η`. -/
@[mmp "lem_bpr_generic_fibre_ample"]
public theorem exists_isAmple_restrictAlong_fiberι {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral U] {π : X ⟶ U}
    [QuasiCompact π] [IsNoetherian (π.fiber (genericPoint U))]
    [IsIntegral (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {L : Divisor X} (hL : IsRelativelyAmpleCartier π L) :
    ∃ h : Divisor.IsCartier (L.restrictAlong (π.fiberι (genericPoint U))),
      Divisor.IsAmple (L.restrictAlong (π.fiberι (genericPoint U))) h := by
  classical
  obtain ⟨hLc, hamp⟩ := hL
  have hB : ∀ Z, π.fiberι (genericPoint U) (componentGenericPoint _ Z) ∉ L.supp :=
    MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant _ L
  have heq : L.restrictAlong (π.fiberι (genericPoint U)) = L.pullback hLc hB := by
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
    have h := Divisor.isPullback_pullback (f := π.fiberι (genericPoint U)) hLc hB
    obtain ⟨W, hyW, φ, hφ⟩ := hLc P.genericPoint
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
  refine ⟨hLc.isCartier_pullback _ hB, ?_⟩
  haveI := hLc.isInvertibleModule_divisorialSheaf
  have hrel : MMP.Mori.IsRelativelyAmple π L.divisorialSheaf := fun y => by
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
    exact ⟨V, hV, hyV, hamp V hV⟩
  have hsq : IsPullback (π.fiberι (genericPoint U)) (π.fiberToSpecResidueField (genericPoint U))
      π (U.fromSpecResidueField (genericPoint U)) :=
    IsPullback.of_hasPullback _ _
  haveI := MMP.Fourfold.isInvertibleModule_pullback (π.fiberι (genericPoint U))
    L.divisorialSheaf
  have hrel' : MMP.Mori.IsRelativelyAmple (π.fiberToSpecResidueField (genericPoint U))
      ((Scheme.Modules.pullback (π.fiberι (genericPoint U))).obj L.divisorialSheaf) := by
    have : QuasiCompact (π.fiberToSpecResidueField (genericPoint U)) :=
      MorphismProperty.of_isPullback (P := @QuasiCompact) hsq ‹_›
    have hL' : Stacks.RelativeAmple.IsRelativelyAmple π L.divisorialSheaf :=
      (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover π _
        ‹_›).mpr hrel
    have h2 := Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback hsq _ hL'
    have h3 := (Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _
      ((AlgebraicGeometry.GrothendieckExistence.modulePullbackIsoPullback
        (π.fiberι (genericPoint U))).app L.divisorialSheaf)).mp h2
    exact (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover _ _
      ‹_›).mp h3
  have hA : Stacks.Ample.IsAmple (π.fiber (genericPoint U))
      ((Scheme.Modules.pullback (π.fiberι (genericPoint U))).obj L.divisorialSheaf) := by
    obtain ⟨V, -, hyV, hA⟩ := hrel' (IsLocalRing.closedPoint _)
    have hV : V = ⊤ := TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun z => by
      rwa [Subsingleton.elim z (IsLocalRing.closedPoint _)])
    subst hV
    have : IsIso ((π.fiberToSpecResidueField (genericPoint U)) ⁻¹ᵁ ⊤).ι :=
      inferInstanceAs (IsIso (π.fiber (genericPoint U)).topIso.hom)
    exact Stacks.RelativeAmpleAffineBase.isAmple_of_isAmple_modulePullback _ _ hA
  obtain ⟨e⟩ := Divisor.nonempty_divisorialSheaf_pullback_iso hLc (π.fiberι (genericPoint U)) hB
  haveI := (hLc.isCartier_pullback _ hB).isInvertibleModule_divisorialSheaf
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mpr hA

end MMP.Flips.IsRelativelyAmpleCartier
