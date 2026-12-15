module
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.GenericFibre.Cartier
public import MMP.AlgebraicGeometry.GenericFibre.CartierSheaf
public import MMP.AlgebraicGeometry.Geometrically.BaseFieldExtensionOrders
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite

/-!
# The divisorial sheaf of a Cartier divisor restricted to the geometric generic fibre

Let `π : X ⟶ U` be a dominant morphism from a normal integral Noetherian scheme to an integral
scheme, with generic point `η` of `U`, generic fibre `j : X_η ⟶ X` and Stein field
`K' = Γ(X_η, 𝒪_{X_η})`, and let `ι : K' → K` be an embedding into a field of characteristic zero
over whose image `K` is algebraic. Let `q : Y ⟶ X_η` be the geometric generic fibre
`Y = X_η ×_{K'} Spec K`. For a Cartier divisor `L` on `X`, its restriction `L_Y = q^♮ j^♮ L` is a
Cartier divisor on `Y`, and its divisorial sheaf is the pull-back of the divisorial sheaf of `L`:
`𝒪_Y(L_Y) ≅ q^* j^* 𝒪_X(L)`.

## Main results

* `IsCartier.nonempty_divisorialSheaf_restrictAlong_geometricGenericFibre_iso`:
  `𝒪_Y(L_Y) ≅ q^* j^* 𝒪_X(L)` for a Cartier divisor `L` on `X`.

## Implementation notes

[BCHM] takes `π` a surjective projective morphism of normal complex projective varieties and
`K = ℂ`. Here `K` is any field of characteristic zero, `π` is dominant, universally closed and
locally of finite type, and `X` is quasi-compact, as a projective variety is. That `X_η` and `Y`
are normal integral Noetherian schemes with `j` and `q` dominant is assumed as instances, since the
restrictions `j^♮`, `q^♮` and the divisorial sheaf on `Y` need them to be stated. The isomorphism
is stated as the existence of an isomorphism of `𝒪_Y`-modules, the pull-back being taken in two
steps, first along `j` and then along `q`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor.IsCartier

/-- **The divisorial sheaf of the restriction to the geometric generic fibre.** Let `π : X ⟶ U`
be a dominant, universally closed morphism, locally of finite type, from a normal integral
Noetherian scheme to an integral scheme, `j : X_η ⟶ X` its generic fibre and `q : Y ⟶ X_η` its
geometric generic fibre along `ι : K' →+* K`, with `K` algebraic over `ι(K')`. If `L` is a Cartier
divisor on `X`, then the divisorial sheaf of `L_Y = q^♮ j^♮ L` is isomorphic to the pull-back
`q^* j^* 𝒪_X(L)`. -/
@[mmp "lem_bfd_geometric_generic_fibre_cartier_sheaf"]
public theorem nonempty_divisorialSheaf_restrictAlong_geometricGenericFibre_iso
    {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral U] (π : X ⟶ U) [IsDominant π]
    [UniversallyClosed π] [LocallyOfFiniteType π]
    [IsIntegral (π.fiber (genericPoint U))] [IsNoetherian (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {K : Type u} [Field K] [CharZero K] (ι : π.steinField →+* K)
    (hι : Algebra.IsAlgebraic ι.range K)
    [IsIntegral (π.geometricGenericFibre ι)] [IsLocallyNoetherian (π.geometricGenericFibre ι)]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IsNormal (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))]
    {L : Divisor X} (hL : L.IsCartier) :
    Nonempty (divisorialSheaf ((L.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))) ≅
      (Scheme.Modules.pullback (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom ι)))).obj
        ((Scheme.Modules.pullback (π.fiberι (genericPoint U))).obj L.divisorialSheaf)) := by
  classical
  have hK : IsField π.steinField := (MMP.Scheme.Hom.isField_steinField_and_finite π).1
  letI : Field π.steinField := hK.toField
  letI : Algebra π.steinField K := ι.toAlgebra
  haveI : CharZero π.steinField := (algebraMap π.steinField K).charZero
  haveI : PerfectField π.steinField := PerfectField.ofCharZero
  haveI : Algebra.IsAlgebraic π.steinField K :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (R := π.steinField) (S := ι.range) (A := K) (B := K)
      (f := ι.rangeRestrict) (g := RingHom.id K) ι.rangeRestrict_surjective
      Function.injective_id rfl
  obtain ⟨e⟩ := nonempty_divisorialSheaf_restrictAlong_fiberι_iso π hL
  obtain ⟨hBc, -⟩ := restrictAlong_fiberι_genericPoint π hL
  have hB' := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
    (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
    (L.restrictAlong (π.fiberι (genericPoint U)))
  have hpb : MMP.Mori.Divisor.IsPullback
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (L.restrictAlong (π.fiberι (genericPoint U))) hB'
      ((L.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))) := by
    refine MMP.Mori.Divisor.IsPullback.of_forall_exists fun E => ?_
    obtain ⟨V, hV, φ, hφ⟩ := hBc ((pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) E.genericPoint)
    have hE : (E.support ∩ ((pullback.fst (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom ι)) ⁻¹ᵁ V : TopologicalSpace.Opens _) : Set _)).Nonempty :=
      (E.genericPoint_mem_iff _).mp hV
    refine ⟨V, φ, hφ, hE, ?_⟩
    obtain ⟨P', -, hP'⟩ := MMP.Mori.PrimeDivisor.exists_support_eq_closure_pullback_fst_genericPoint
      (k := π.steinField) (L := K) (π.fiber (genericPoint U)).toSpecΓ E
    rw [MMP.Mori.DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ hP']
    have hP'V : (P'.support ∩ (V : Set _)).Nonempty :=
      (P'.genericPoint_mem_iff V).mp (by rw [hP']; exact hV)
    rw [hφ P' hP'V]
    have h4 := MMP.Mori.PrimeDivisor.ord_map_pullback_fst_genericPoint (k := π.steinField)
      (L := K) (π.fiber (genericPoint U)).toSpecΓ E P' hP' φ
    rw [← h4]
    have hp := MMP.Mori.Divisor.isPullback_principalDivisor_functionFieldMap
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) φ
    have hE0 : (E.support ∩ ((pullback.fst (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom ι)) ⁻¹ᵁ ⊤ : TopologicalSpace.Opens _) : Set _)).Nonempty :=
      (E.genericPoint_mem_iff _).mp trivial
    have h5 := hp ⊤ φ (MMP.Mori.Divisor.isLocalEquation_principalDivisor φ ⊤) E hE0
    have hZ := E.map_componentGenericPoint_mem _ hE
    have hW := MMP.Mori.mem_pointComponent
      ((pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
        (MMP.Mori.componentGenericPoint _ E.component))
    obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZ (hB' _) hW
    rw [MMP.Mori.pullbackComponent_eq hB' hφ hZ hW a ha]
    rw [MMP.Mori.pullbackComponent_eq _ (MMP.Mori.Divisor.isLocalEquation_principalDivisor φ ⊤)
      trivial hW a ha] at h5
    exact h5
  have heq := MMP.Mori.Divisor.IsPullback.pullback_eq hBc hpb
  rw [← heq]
  obtain ⟨e2⟩ := MMP.Mori.Divisor.nonempty_divisorialSheaf_pullback_iso hBc
    (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι))) hB'
  exact ⟨e2 ≪≫ (Scheme.Modules.pullback (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
    (Spec.map (CommRingCat.ofHom ι)))).mapIso e⟩

end MMP.Mori.Divisor.IsCartier
