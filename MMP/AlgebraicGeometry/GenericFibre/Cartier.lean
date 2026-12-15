module
public import MMP.AlgebraicGeometry.GenericFibre.Coefficients
public import MMP.AlgebraicGeometry.GenericFibre.Orders
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant

/-!
# Restriction of Cartier divisors to the generic fibre

Let `π : X ⟶ U` be a morphism from a Noetherian normal scheme to an integral scheme, let `η` be
the generic point of `U`, and let `j : X_η ⟶ X` be the inclusion of the generic fibre
`X_η = π.fiber η`. If `L` is a Cartier divisor on `X`, then the restriction `j^♮ L` of `L` along
`j` is a Cartier divisor on `X_η`, and if `φ ∈ K(X)^×` is a local equation of `L` on an open
`W ⊆ X`, then the pull-back `j^* φ ∈ K(X_η)^×` is a local equation of `j^♮ L` on `j⁻¹(W)`.

The morphism `j` identifies the points of `X_η` with the points of `X` lying over `η`, preserves
codimension, and induces isomorphisms of local rings. A prime divisor `Q` of `X_η`, with generic
point `ξ_Q`, meets `j⁻¹(W)` for an open `W ⊆ X` exactly when the closure of `j(ξ_Q)` meets `W`.

## Main results

* `IsCartier.restrictAlong_fiberι_genericPoint`: the restriction of a Cartier divisor to the
  generic fibre is Cartier, and local equations pull back along `j` to local equations.

## Implementation notes

In [BCHM], §3.1, `π` is a dominant projective morphism from a normal complex variety to a variety.
In `IsCartier.restrictAlong_fiberι_genericPoint`, `X` is only assumed to be a Noetherian normal
scheme and `U` to be integral, while instance arguments require `X_η` to be Noetherian, normal and
irreducible and `j` to be dominant. When `π` is a dominant projective morphism of varieties, `X_η`
is Noetherian, normal and irreducible and `j` is dominant.

A unit `φ` of `K(X)` is pulled back along `j` by `pullbackRationalFunction` under the hypothesis
that `j` sends the generic point `ξ` of `X_η` outside `Supp div(φ)`. Since `j` is dominant, `j(ξ)`
is the generic point of `X`, so `j(ξ) ∉ Supp div(φ)` holds for every unit `φ`, but
`IsCartier.restrictAlong_fiberι_genericPoint` takes `hφ : j(ξ) ∉ Supp div(φ)` as an explicit
argument.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori.Divisor

/-- The image of an irreducible space under a dominant morphism is irreducible. -/
private theorem irreducibleSpace_of_isDominant {A B : Scheme.{u}} (f : A ⟶ B) [IsDominant f]
    [IrreducibleSpace A] : IrreducibleSpace B := by
  rw [irreducibleSpace_def]
  have h : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ A).image _ f.continuous.continuousOn
  have := h.closure
  rwa [f.denseRange.closure_range] at this

/-- Along a dominant morphism of normal integral Noetherian schemes, the order of
`pullbackRationalFunction` along a prime divisor is the order of the transported function. -/
private theorem ord_pullbackRationalFunction_eq {A B : Scheme.{u}}
    [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B] [CompactSpace B]
    [IsIntegral A] [IsLocallyNoetherian A] [IsNormal A] [CompactSpace A]
    (f : A ⟶ B) [IsDominant f] (φ : (RationalFunctions B)ˣ)
    (hφ : ∀ Z : irreducibleComponents A, f (componentGenericPoint A Z) ∉ (principalDivisor φ).supp)
    (Q : PrimeDivisor A) :
    Q.ord (pullbackRationalFunction f φ hφ) = Q.ord (Units.map
      ((rationalFunctionsEquivFunctionField A).symm.toRingHom.comp
        ((functionFieldMap f).comp
          (rationalFunctionsEquivFunctionField B).toRingHom)).toMonoidHom φ) := by
  have hBc : (principalDivisor φ).IsCartier :=
    fun _ => ⟨⊤, trivial, φ, isLocalEquation_principalDivisor φ ⊤⟩
  have h₁ := isPullback_principalDivisor (f := f) φ hφ
  have h₂ := isPullback_principalDivisor_functionFieldMap f φ
  exact congrArg (fun D : Divisor A => D.coeff Q) (IsPullback.eq hBc h₁ (hB := hφ) h₂)

/-- Let `j : X_η ⟶ X` be the generic fibre of `π : X ⟶ U`. The restriction `j^♮ L` of a Cartier
divisor `L` on `X` is a Cartier divisor on `X_η`. Moreover, if `φ` is a local equation of `L` on
an open `W ⊆ X`, then the pull-back `j^* φ` is a local equation of `j^♮ L` on `j⁻¹(W)`. -/
@[mmp "lem_bpr_generic_fibre_cartier"]
public theorem IsCartier.restrictAlong_fiberι_genericPoint {X U : Scheme.{u}}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral U] (π : X ⟶ U)
    [IsNoetherian (π.fiber (genericPoint U))] [IsNormal (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    {L : Divisor X} (hL : L.IsCartier) :
    IsCartier (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) L) ∧
      ∀ (W : X.Opens) (φ : (RationalFunctions X)ˣ), L.IsLocalEquation W φ →
        ∀ hφ : ∀ Z : irreducibleComponents (π.fiber (genericPoint U)),
            π.fiberι (genericPoint U) (componentGenericPoint _ Z) ∉ (principalDivisor φ).supp,
          IsLocalEquation (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) L)
            (π.fiberι (genericPoint U) ⁻¹ᵁ W)
            (pullbackRationalFunction (π.fiberι (genericPoint U)) φ hφ) := by
  classical
  haveI : IrreducibleSpace X := irreducibleSpace_of_isDominant (π.fiberι (genericPoint U))
  haveI : IsReduced X := inferInstance
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI : IsReduced (π.fiber (genericPoint U)) := inferInstance
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : IsLocallyNoetherian (π.fiber (genericPoint U)) := inferInstance
  haveI : CompactSpace (π.fiber (genericPoint U)) := inferInstance
  have main : ∀ (W : X.Opens) (φ : (RationalFunctions X)ˣ), L.IsLocalEquation W φ →
        ∀ hφ : ∀ Z : irreducibleComponents (π.fiber (genericPoint U)),
            π.fiberι (genericPoint U) (componentGenericPoint _ Z) ∉ (principalDivisor φ).supp,
          IsLocalEquation (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) L)
            (π.fiberι (genericPoint U) ⁻¹ᵁ W)
            (pullbackRationalFunction (π.fiberι (genericPoint U)) φ hφ) := by
    intro W φ hφW hφ Q hQ
    obtain ⟨e, he⟩ := PrimeDivisor.exists_equiv_isHorizontal_fiber_genericPoint π
    have hP := he Q
    have h1 := DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq
      (π.fiberι (genericPoint U)) L hP
    have hQW : Q.genericPoint ∈ π.fiberι (genericPoint U) ⁻¹ᵁ W :=
      (Q.genericPoint_mem_iff _).mpr hQ
    have hPW : ((e Q : PrimeDivisor X).support ∩ (W : Set X)).Nonempty :=
      ((e Q : PrimeDivisor X).genericPoint_mem_iff W).mp (by rw [hP]; exact hQW)
    have h2 := hφW (e Q : PrimeDivisor X) hPW
    have h3 := PrimeDivisor.ord_map_fiberι_genericPoint π Q (e Q : PrimeDivisor X) hP φ
    rw [h1, h2, ← h3, ord_pullbackRationalFunction_eq]
  refine ⟨fun x => ?_, main⟩
  obtain ⟨W, hxW, φ, hφ⟩ := hL (π.fiberι (genericPoint U) x)
  exact ⟨π.fiberι (genericPoint U) ⁻¹ᵁ W, hxW, _,
    main W φ hφ (fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z)⟩

end MMP.Mori.Divisor
