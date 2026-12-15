module
public import MMP.AlgebraicGeometry.FiberSpace.HorizontalPrimeDivisor
public import MMP.AlgebraicGeometry.FiberSpace.NumericallyTrivialDescent

/-!
# Prime divisors of the generic fibre

Let `π : X ⟶ U` be a morphism of schemes with `U` integral, let `η` be the generic point of `U`
and let `j : X_η ⟶ X` be the projection from the generic fibre `X_η = X ×_U Spec κ(η)`. For a
prime divisor `P'` of `X_η` with generic point `ξ_{P'}`, the closure `c(P')` of `j(ξ_{P'})` in `X`
is a prime divisor of `X`, and `P' ↦ c(P')` is a bijection from the prime divisors of `X_η` onto
the prime divisors of `X` that are horizontal over `U`.

The map `j` is a homeomorphism onto the fibre `π⁻¹(η)`, the fibre `π⁻¹(η)` is stable under
generization, and `j` induces isomorphisms of local rings, so `j` preserves codimension. A prime
divisor `P` of `X` is horizontal over `U` exactly when the generic point of `P` lies over `η`.

## Main results

* `exists_equiv_isHorizontal_fiber_genericPoint`: there is a bijection `e` from the prime divisors
  of `X_η` onto the horizontal prime divisors of `X` such that the generic point of `e P'` is
  `j(ξ_{P'})`.

## Implementation notes

[BCHM], §3.1, assumes that `π` is a dominant projective morphism from a normal complex variety to a
variety. Only the integrality of `U` is needed, so that `η` exists and `j` induces isomorphisms of
local rings, and `exists_equiv_isHorizontal_fiber_genericPoint` is stated for an arbitrary morphism
`π` to an integral scheme. When `π` is not dominant, `X_η` has no prime divisors and no prime
divisor of `X` is horizontal over `U`.

A prime divisor `P` of `X` with generic point `ξ_P` is determined by `ξ_P`, and the support of `P`
is the closure of `ξ_P`. The prime divisor `c(P')` is described by the generic point `j(ξ_{P'})`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

/-- A prime divisor `P` of `X` is horizontal over an integral scheme `U` exactly when the generic
point of `P` lies over the generic point of `U`. -/
private theorem isHorizontal_iff_map_genericPoint {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral U]
    (P : PrimeDivisor X) : P.IsHorizontal π ↔ π P.genericPoint = _root_.genericPoint U := by
  have hs : (P.support : Set X) = closure {P.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure P
  unfold IsHorizontal
  rw [hs]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : Dense (closure {π P.genericPoint} : Set U) :=
      h.mono ((image_closure_subset_closure_image π.continuous).trans (by simp))
    have h2 : IsGenericPoint (π P.genericPoint) (Set.univ : Set U) := by
      simpa [IsGenericPoint, dense_iff_closure_eq] using h1.closure_eq
    exact ((genericPoint_spec U).eq h2).symm
  · refine (dense_iff_closure_eq.mpr (genericPoint_spec U)).mono ?_
    rintro _ rfl
    exact ⟨P.genericPoint, subset_closure rfl, h⟩

/-- For a morphism `π : X ⟶ U` to an integral scheme with generic point `η`, sending a prime
divisor `P'` of the generic fibre `X_η` to the closure of `j(ξ_{P'})`, where `j : X_η ⟶ X` is the
projection, is a bijection onto the prime divisors of `X` horizontal over `U`. -/
@[mmp "lem_bpr_generic_fibre_primes"]
public theorem exists_equiv_isHorizontal_fiber_genericPoint {X U : Scheme.{u}} (π : X ⟶ U)
    [IsIntegral U] :
    ∃ e : PrimeDivisor (π.fiber (_root_.genericPoint U)) ≃
        {P : PrimeDivisor X // P.IsHorizontal π},
      ∀ P', (e P' : PrimeDivisor X).genericPoint =
        π.fiberι (_root_.genericPoint U) P'.genericPoint := by
  classical
  let f : PrimeDivisor (π.fiber (_root_.genericPoint U)) →
      {P : PrimeDivisor X // P.IsHorizontal π} :=
    fun Q => ⟨MMP.Flips.fiberPrimeDivisor π Q,
      (isHorizontal_iff_map_genericPoint π _).2
        (MMP.Flips.map_genericPoint_fiberPrimeDivisor Q)⟩
  have hf : Function.Bijective f :=
    ⟨fun Q Q' h => MMP.Flips.fiberPrimeDivisor_injective (congrArg Subtype.val h),
      fun ⟨P, hP⟩ => by
        obtain ⟨Q, hQ⟩ := MMP.Flips.mem_range_fiberPrimeDivisor
          ((isHorizontal_iff_map_genericPoint π P).1 hP)
        exact ⟨Q, Subtype.ext hQ⟩⟩
  exact ⟨Equiv.ofBijective f hf, MMP.Flips.genericPoint_fiberPrimeDivisor⟩

end MMP.Mori.PrimeDivisor
