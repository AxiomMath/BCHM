module
public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
public import MMP.AlgebraicGeometry.GenericFibre.Principal
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant

/-!
# Global sections on the generic fibre

Let `π : X ⟶ U` be a dominant morphism from a normal integral Noetherian scheme `X` to an integral
scheme `U` with generic point `η`, and let `j : X_η ⟶ X` be the inclusion of the generic fibre
`X_η` of `π`. Pull-back along `j` identifies the function field `K(X)` with `K(X_η)`. A prime
divisor `P` of `X` is horizontal over `U` if `π(P)` is dense in `U`. For a divisor `M = ∑ m_P P` on
`X`, the restriction `j^♮ M` is the divisor on `X_η` whose coefficient at a prime divisor `Q` with
generic point `ξ_Q` is `m_P` when the closure `P` of `j(ξ_Q)` is a prime divisor of `X`, and `0`
otherwise. A rational function `φ ∈ K(X)` pulls back along `j` to a global section of
`𝒪_{X_η}(j^♮ M)` if and only if `φ = 0` or `div(φ) + M` has nonnegative coefficient at every
horizontal prime divisor of `X`.

## Main results

* `Mori.pullbackRat_preimage_divisorialSections_restrictAlong_fiberι`: the global sections of
  `𝒪_{X_η}(j^♮ M)` inside `K(X)`.

## Implementation notes

The pull-back `K(X) → K(X_η)` is `Mori.pullbackRat j`, the restriction `j^♮ M` is
`Mori.DivisorWithCoeffs.restrictAlong j M`, and `H⁰(X_η, 𝒪_{X_η}(j^♮ M))` is
`Fourfold.divisorialSections (j^♮ M)`. The global sections of `𝒪_{X_η}(j^♮ M)` are viewed in `K(X)`
as the preimage of `Fourfold.divisorialSections (j^♮ M)` under `Mori.pullbackRat j`.

[BCHM] takes `X` and `U` to be complex varieties and `π` to be projective, whereas
`Mori.pullbackRat_preimage_divisorialSections_restrictAlong_fiberι` takes `π` to be any dominant
morphism from a normal integral Noetherian scheme to an integral scheme. Forming `j^♮ M` and
`Fourfold.divisorialSections (j^♮ M)` requires `X_η` to be integral, Noetherian and normal and `j`
to be dominant, so the theorem takes `IsIntegral X_η`, `IsNoetherian X_η`, `IsNormal X_η` and
`IsDominant j` as instance arguments.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- On an integral scheme, a nonzero rational function is a unit. -/
private theorem isUnit_of_ne_zero_rationalFunctions {Z : Scheme.{u}} [IsIntegral Z]
    (φ : RationalFunctions Z) (h : φ ≠ 0) : IsUnit φ := by
  have hsub : Subsingleton (irreducibleComponents Z) := by
    have h1 := irreducibleComponents_eq_singleton (X := Z)
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : a.1 ∈ ({Set.univ} : Set (Set Z)) := by rw [← h1]; exact a.2
    have hb : b.1 ∈ ({Set.univ} : Set (Set Z)) := by rw [← h1]; exact b.2
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  obtain ⟨Z', hZ⟩ := Function.ne_iff.mp h
  refine Pi.isUnit_iff.mpr fun Z'' => ?_
  obtain rfl : Z'' = Z' := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (RationalFunctions.isField_stalk Z Z'').mul_inv_cancel hZ
  exact ⟨⟨_, b, hb, by rw [mul_comm]; exact hb⟩, rfl⟩

/-- A unit `u` of `K(Z)` is a global section of `𝒪_Z(D)` exactly when `div u + D` is nonnegative
along every prime divisor. -/
private theorem coe_unit_mem_divisorialSections_iff {Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z] (D : Divisor Z)
    (u : (RationalFunctions Z)ˣ) :
    (u : RationalFunctions Z) ∈ MMP.Fourfold.divisorialSections D ↔
      ∀ P : PrimeDivisor Z, 0 ≤ (principalDivisor u + D).coeff P := by
  have key : ∀ E : PrimeDivisor Z, E.OrdGE (-D.coeff E) ((u : RationalFunctions Z) E.component) ↔
      0 ≤ (principalDivisor u + D).coeff E := by
    intro E
    haveI := (RationalFunctions.isField_stalk Z E.component).nontrivial
    have hne : (u : RationalFunctions Z) E.component ≠ 0 :=
      (u.isUnit.map (Pi.evalRingHom _ E.component)).ne_zero
    unfold PrimeDivisor.OrdGE
    rw [E.valuation_component u, WithZero.exp_le_exp]
    simp only [hne, false_or, DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
    omega
  rw [MMP.Fourfold.mem_divisorialSections]
  refine ⟨fun h E => (key E).mp (h E ⟨E.genericPoint, ?_, trivial⟩),
    fun h E _ => (key E).mpr (h E)⟩
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

/-- **Global sections on the generic fibre.** For a dominant morphism `π : X ⟶ U` from a normal
integral Noetherian scheme to an integral scheme, with generic fibre `j : X_η ⟶ X`, and a divisor
`M` on `X` with restriction `j^♮ M` to `X_η`: read in `K(X)` through `j`, the global sections of
`𝒪_{X_η}(j^♮ M)` are `0` and the `φ ∈ K(X)^×` with `coeff_P(div φ + M) ≥ 0` for every horizontal
prime divisor `P` of `X`. -/
@[mmp "lem_bpr_generic_fibre_global_sections"]
public theorem pullbackRat_preimage_divisorialSections_restrictAlong_fiberι {X U : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral U]
    (π : X ⟶ U) [IsDominant π]
    [IsIntegral (π.fiber (genericPoint U))] [IsNoetherian (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    (M : Divisor X) :
    pullbackRat (π.fiberι (genericPoint U)) ⁻¹'
        (MMP.Fourfold.divisorialSections
          (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) M) : Set _) =
      {φ | φ = 0 ∨ ∃ ψ : (RationalFunctions X)ˣ, (ψ : RationalFunctions X) = φ ∧
        ∀ P : PrimeDivisor X, P.IsHorizontal π → 0 ≤ (principalDivisor ψ + M).coeff P} := by
  haveI : IsNoetherian X := ⟨⟩
  set j := π.fiberι (genericPoint U)
  obtain ⟨e, he⟩ := PrimeDivisor.exists_equiv_isHorizontal_fiber_genericPoint π
  ext φ
  simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_setOf_eq]
  by_cases h0 : φ = 0
  · subst h0
    simp
  · obtain ⟨ψ, rfl⟩ := isUnit_of_ne_zero_rationalFunctions φ h0
    have hB := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant j (principalDivisor ψ)
    rw [← coe_pullbackRationalFunction j ψ hB, coe_unit_mem_divisorialSections_iff,
      Divisor.IsPullback.eq (Divisor.isCartier_principalDivisor ψ)
        (Divisor.isPullback_principalDivisor ψ hB)
        (Divisor.isPullback_principalDivisor_functionFieldMap j ψ),
      ← restrictAlong_fiberι_principalDivisor π ψ]
    have hcoeff : ∀ P' : PrimeDivisor (π.fiber (genericPoint U)),
        ((principalDivisor ψ).restrictAlong j + DivisorWithCoeffs.restrictAlong j M).coeff P' =
          (principalDivisor ψ + M).coeff (e P').1 := by
      intro P'
      rw [DivisorWithCoeffs.coeff_add,
        DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ (he P'),
        DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ _ (he P'),
        DivisorWithCoeffs.coeff_add]
    refine ⟨fun h => Or.inr ⟨ψ, rfl, fun P hP => ?_⟩, ?_⟩
    · obtain ⟨P', hP'⟩ := e.surjective ⟨P, hP⟩
      have := h P'
      rwa [hcoeff, hP'] at this
    · rintro (h | ⟨ψ', hψ', h⟩)
      · exact absurd h h0
      · obtain rfl : ψ' = ψ := Units.ext hψ'
        intro P'
        rw [hcoeff]
        exact h _ (e P').2

end MMP.Mori
