module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.VerticalDivisor
public import MMP.AlgebraicGeometry.Divisor.AlgebraicHartogsUnits
public import MMP.AlgebraicGeometry.SpreadingOut.LocalEquations
public import MMP.AlgebraicGeometry.Singularities.AdjointIdeal.GeneralMember

/-!
# Vertical principal divisors come from the base

Let `f : X ⟶ Y` be a morphism of integral schemes with `f_* 𝒪_X = 𝒪_Y`, where `X` is normal and
Noetherian, and let `ϑ` be a nonzero rational function on `X` whose principal divisor `div_X(ϑ)`
is vertical over `Y`. Then `ϑ = f^* θ` for a nonzero rational function `θ` on `Y`.

The images of the finitely many prime divisors in the support of `div_X(ϑ)` are not dense, so the
complement `U` of their closures is a dense open subset of `Y`. Along every prime divisor of the
normal scheme `f⁻¹(U)` the order of `ϑ` is zero, so `ϑ` is a unit of `𝒪_X(f⁻¹(U))` by the algebraic
Hartogs lemma, and `𝒪_X(f⁻¹(U)) = 𝒪_Y(U)`.

## Main results

* `Mori.exists_functionFieldMap_eq_of_isVertical_principalDivisor`: a unit `ϑ` of `K(X)` with
  `div_X(ϑ)` vertical over `Y` is the image `f^* θ` of a unit `θ` of `K(Y)`.

## Implementation notes

* In [Ambro2004] `f` is a proper surjective morphism of complex normal varieties with
  `f_* 𝒪_X = 𝒪_Y`. The argument uses only that `X` is integral, normal and Noetherian (the
  principal divisor is defined for Noetherian normal schemes), that `Y` is integral, and that
  `f^♯ : 𝒪_Y(U) → 𝒪_X(f⁻¹(U))` is an isomorphism for every open `U ⊆ Y`; properness, normality
  of `Y` and the base field are dropped. Surjectivity is weakened to dominance, which is what
  makes the pull-back of rational functions `AlgebraicGeometry.functionFieldMap f` defined.
* `ϑ` is a unit of the function field `X.functionField`; the principal divisor
  `Mori.principalDivisor` takes a unit of the ring of rational functions, and the two are
  identified by `Mori.rationalFunctionsEquivFunctionField`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Vertical principal divisors come from the base.** Let `f : X ⟶ Y` be a dominant morphism of
integral schemes with `f_* 𝒪_X = 𝒪_Y`, where `X` is normal and Noetherian. If the principal divisor
of a nonzero rational function `ϑ` on `X` is vertical over `Y`, then `ϑ = f^* θ` for a nonzero
rational function `θ` on `Y`. -/
@[mmp "lem_msp_vertical_principal"]
public theorem exists_functionFieldMap_eq_of_isVertical_principalDivisor {X Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (hf : ∀ U : Y.Opens, IsIso (f.app U)) (ϑ : X.functionFieldˣ)
    (hϑ : (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
      ϑ)).IsVertical f) :
    ∃ θ : Y.functionFieldˣ, functionFieldMap f (θ : Y.functionField) = ϑ := by
  have hφ : (ϑ : X.functionField) ≠ 0 := ϑ.ne_zero
  have hcoeff : ∀ P : PrimeDivisor X,
      (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
        ϑ)).coeff P = X.ord (ϑ : X.functionField) P.genericPoint := fun P => by
    have := coeff_principalDivisor_mk0 (ϑ : X.functionField) hφ P
    rwa [show Units.mk0 (ϑ : X.functionField) hφ = ϑ from Units.ext rfl] at this
  let C : Set Y := ⋃ Q ∈ (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
        ϑ)).support, closure (f '' (Q.support : Set X))
  have hC : IsClosed C := isClosed_biUnion_finset fun Q _ => isClosed_closure
  let U : Y.Opens := ⟨Cᶜ, hC.isOpen_compl⟩
  have hgU : genericPoint Y ∈ U := by
    intro hmem
    simp only [C, Set.mem_iUnion] at hmem
    obtain ⟨Q, hQ, hg⟩ := hmem
    apply hϑ Q hQ
    unfold PrimeDivisor.IsHorizontal
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec Y).def]
    exact closure_minimal (Set.singleton_subset_iff.2 hg) isClosed_closure
  haveI : Nonempty U := ⟨⟨_, hgU⟩⟩
  obtain ⟨x₀, hx₀⟩ := f.denseRange.exists_mem_open U.isOpen ⟨_, hgU⟩
  haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨s, hs⟩ := MMP.Threefold.Bridges.exists_units_germToFunctionField_eq_of_forall_ord_eq_zero
    (f ⁻¹ᵁ U) hφ (fun Γ ⟨x, hxΓ, hxU⟩ => by
      by_contra hne
      have hmem : Γ ∈ (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
        ϑ)).support := by
        rw [Finsupp.mem_support_iff]
        exact fun h => hne ((hcoeff Γ).symm.trans h)
      exact hxU (Set.mem_iUnion₂.2 ⟨Γ, hmem, subset_closure ⟨x, hxΓ, rfl⟩⟩))
  haveI := hf U
  let e : Γ(Y, U) ≃+* Γ(X, f ⁻¹ᵁ U) := (asIso (f.app U)).commRingCatIsoToRingEquiv
  let u : Γ(Y, U)ˣ := Units.map e.symm.toMonoidHom s
  have heu : e (u : Γ(Y, U)) = (s : Γ(X, f ⁻¹ᵁ U)) := e.apply_symm_apply _
  refine ⟨Units.map (Y.germToFunctionField U).hom.toMonoidHom u, ?_⟩
  change functionFieldMap f ((Y.germToFunctionField U).hom (u : Γ(Y, U))) = _
  rw [MMP.Spreading.functionFieldMap_germToFunctionField f U (f ⁻¹ᵁ U) le_rfl]
  have h1 : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (u : Γ(Y, U)) = (s : Γ(X, f ⁻¹ᵁ U)) := by
    rw [← heu]
    simp only [e, Scheme.Hom.appLE, Scheme.Hom.map_appLE]
    simp [e, Scheme.Hom.appLE]
    rfl
  rw [h1]
  exact hs

end MMP.Mori
