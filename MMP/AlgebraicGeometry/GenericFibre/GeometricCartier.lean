module
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.Geometrically.BaseFieldExtensionOrders
public import MMP.AlgebraicGeometry.GenericFibre.Coefficients
public import MMP.AlgebraicGeometry.GenericFibre.Orders

/-!
# Cartier divisors restrict to Cartier divisors on the geometric generic fibre

Let `π : X ⟶ U` be a dominant morphism from a normal integral Noetherian scheme to an integral
scheme, with generic point `η` of `U`, generic fibre `j : X_η ⟶ X` and Stein field
`K' = Γ(X_η, 𝒪_{X_η})`, and let `ι : K' → K` be an embedding into a field of characteristic zero
over whose image `K` is algebraic. Let `q : Y ⟶ X_η` be the geometric generic fibre
`Y = X_η ×_{K'} Spec K`. For a divisor `L` on `X` write `L_Y = q^♮ j^♮ L` for its restriction
to `Y`.

If `L` is Cartier, then so is `L_Y`, and its local equations come from those of `L`: if `g` is a
local equation of `L` on an open `W ⊆ X`, then its pull-back `q^* j^* g` is a local equation of
`L_Y` on `q⁻¹ j⁻¹ W`.

## Main results

* `Mori.Divisor.IsCartier.restrictAlong_geometricGenericFibre`: `L_Y` is Cartier, with local
  equations `q^* j^* g` on `q⁻¹ j⁻¹ W`.

## Implementation notes

In [BCHM], `π` is a surjective projective morphism of normal complex projective varieties and
`K = ℂ`. Here `K` is any field of characteristic zero, `π` is dominant, universally closed and
locally of finite type, which is what makes `K'` a field finite over `κ(η)`, and the image
`ι(K')` is the subring `ι.range` of `K`.

The facts that `X_η` and `Y` are normal integral Noetherian schemes, that `j` is dominant and
that `q` is dominant hold in this setting; they are assumed as instances, since the restrictions
`j^♮`, `q^♮` and the notion of a Cartier divisor on `X_η` and `Y` need them to be stated.

A rational function `g` on `X` is transported to `Y` through the identifications of the rings of
rational functions of the integral schemes `X`, `X_η`, `Y` with their function fields and the
maps of function fields `functionFieldMap j` and `functionFieldMap q`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor.IsCartier

/-- **Cartier divisors restrict to Cartier divisors on the geometric generic fibre.** Let
`π : X ⟶ U` be a dominant, universally closed morphism, locally of finite type, from a normal
integral Noetherian scheme to an integral scheme, `j : X_η ⟶ X` its generic fibre and
`q : Y ⟶ X_η` its geometric generic fibre along `ι : K' →+* K`, where `K'` is the Stein field
of `π` and `K` is a field of characteristic zero algebraic over `ι(K')`. If `L` is a Cartier
divisor on `X`, then `L_Y = q^♮ j^♮ L` is a Cartier divisor on `Y`, and whenever `g` is a local
equation of `L` on an open `W` of `X`, its pull-back `q^* j^* g` is a local equation of `L_Y` on
`q⁻¹ j⁻¹ W`. -/
@[mmp "lem_bfd_geometric_generic_fibre_cartier"]
public theorem restrictAlong_geometricGenericFibre {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral U] (π : X ⟶ U) [IsDominant π]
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
    Divisor.IsCartier ((L.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))) ∧
      ∀ (W : X.Opens) (g : (RationalFunctions X)ˣ), L.IsLocalEquation W g →
        Divisor.IsLocalEquation ((L.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
            (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
              (Spec.map (CommRingCat.ofHom ι))))
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)) ⁻¹ᵁ
            (π.fiberι (genericPoint U) ⁻¹ᵁ W))
          (Units.map
            ((rationalFunctionsEquivFunctionField (π.geometricGenericFibre ι)).symm.toRingHom.comp
              ((functionFieldMap (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
                  (Spec.map (CommRingCat.ofHom ι)))).comp
                ((functionFieldMap (π.fiberι (genericPoint U))).comp
                  (rationalFunctionsEquivFunctionField X).toRingHom))).toMonoidHom g) := by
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
  obtain ⟨e, he⟩ := MMP.Mori.PrimeDivisor.exists_equiv_isHorizontal_fiber_genericPoint π
  have main : ∀ (W : X.Opens) (g : (RationalFunctions X)ˣ), L.IsLocalEquation W g →
      Divisor.IsLocalEquation ((L.restrictAlong (π.fiberι (genericPoint U))).restrictAlong
            (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
              (Spec.map (CommRingCat.ofHom ι))))
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)) ⁻¹ᵁ
            (π.fiberι (genericPoint U) ⁻¹ᵁ W))
          (Units.map
            ((rationalFunctionsEquivFunctionField (π.geometricGenericFibre ι)).symm.toRingHom.comp
              ((functionFieldMap (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
                  (Spec.map (CommRingCat.ofHom ι)))).comp
                ((functionFieldMap (π.fiberι (genericPoint U))).comp
                  (rationalFunctionsEquivFunctionField X).toRingHom))).toMonoidHom g) := by
    intro W g hg Q hQ
    obtain ⟨P', -, hP'⟩ := MMP.Mori.PrimeDivisor.exists_support_eq_closure_pullback_fst_genericPoint
      (k := π.steinField) (L := K) (π.fiber (genericPoint U)).toSpecΓ Q
    rw [MMP.Mori.DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ hP']
    have hP := he P'
    rw [MMP.Mori.DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ hP]
    have hQW : Q.genericPoint ∈
        (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)) ⁻¹ᵁ
          (π.fiberι (genericPoint U) ⁻¹ᵁ W)) := (Q.genericPoint_mem_iff _).mpr hQ
    have hPW : ((e P' : MMP.Mori.PrimeDivisor X).support ∩ (W : Set X)).Nonempty := by
      refine ((e P' : MMP.Mori.PrimeDivisor X).genericPoint_mem_iff W).mp ?_
      rw [hP]
      show π.fiberι (genericPoint U) P'.genericPoint ∈ W
      have : (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
          (Spec.map (CommRingCat.ofHom ι))) Q.genericPoint ∈
          (π.fiberι (genericPoint U) ⁻¹ᵁ W) := hQW
      rw [← hP'] at this
      exact this
    rw [hg _ hPW]
    have h3 := MMP.Mori.PrimeDivisor.ord_map_fiberι_genericPoint π P'
      (e P' : MMP.Mori.PrimeDivisor X) hP g
    have h4 := MMP.Mori.PrimeDivisor.ord_map_pullback_fst_genericPoint (k := π.steinField)
      (L := K) (π.fiber (genericPoint U)).toSpecΓ Q P' hP'
      (Units.map ((rationalFunctionsEquivFunctionField (π.fiber (genericPoint U))).symm.toRingHom.comp
          ((functionFieldMap (π.fiberι (genericPoint U))).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom g)
    rw [← h3]
    refine h4.symm.trans ?_
    congr 1
    ext
    simp
  refine ⟨fun y => ?_, main⟩
  obtain ⟨W, hxW, g, hg⟩ := hL (π.fiberι (genericPoint U)
    (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)) y))
  exact ⟨_, hxW, _, main W g hg⟩

end MMP.Mori.Divisor.IsCartier
