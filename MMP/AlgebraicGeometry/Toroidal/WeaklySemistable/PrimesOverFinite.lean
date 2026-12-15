module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOverComponents

/-!
# Finitely many prime divisors lie over a prime divisor

Let `h : V ⟶ T` be a morphism of schemes over a field `k` that is weakly semistable with respect
to a divisor `DT` on `T`, and let `P` be a prime divisor of `T`. The prime divisors `Q` of `V` with
`h(Q) = P` are the irreducible components of the closed subset `h⁻¹(P)` of the Noetherian space
`V`, so there are only finitely many of them.

## Main results

* `IsWeaklySemistableWithReducedFibres.finite_primesOver`: the set
  `Mori.PrimeDivisor.primesOver h P` is finite.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.IsWeaklySemistableWithReducedFibres

open MMP.Mori

/-- If `h : V ⟶ T` is weakly semistable with respect to a divisor `DT` on `T` and `P` is a prime
divisor of `T`, then only finitely many prime divisors `Q` of `V` satisfy `h(Q) = P`. -/
@[mmp "lem_msp_primes_over_finite"]
public theorem finite_primesOver {k : Type u} [Field k] {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)}
    {DT : Divisor T} {h : V ⟶ T} (hh : IsWeaklySemistableWithReducedFibres sT DT h)
    (P : Mori.PrimeDivisor T) : (Mori.PrimeDivisor.primesOver h P).Finite := by
  haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
  haveI : QuasiCompact (h ≫ sT) := hh.isNormalVariety.1.toQuasiCompact
  haveI : CompactSpace V := by
    have := QuasiCompact.isCompact_preimage (f := h ≫ sT) Set.univ isOpen_univ isCompact_univ
    exact ⟨by simpa using this⟩
  haveI : IsLocallyNoetherian (Spec (.of k)) := inferInstance
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sT)
  haveI : IsNoetherian V := ⟨⟩
  have hPcl : IsClosed (P.support : Set T) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]; exact isClosed_closure
  have hfin := MMP.Intersection.finite_setOf_maximal_isIrreducible_subset (α := V)
    (hPcl.preimage h.continuous)
  have himg := hh.image_support_primesOver P
  refine Set.Finite.of_finite_image (f := AlgebraicGeometry.PrimeDivisor.support) ?_ ?_
  · rw [himg]; exact hfin
  · intro Q _ Q' _ hQ
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    have h1 : Q.genericPoint ∈ (Q'.support : Set V) := by
      rw [← hQ, AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
      exact subset_closure rfl
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint] at h1
    have h2 : Q'.genericPoint ⤳ Q.genericPoint := specializes_iff_mem_closure.mpr h1
    have h3 : Q'.genericPoint ∈ (Q.support : Set V) := by
      rw [hQ, AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
      exact subset_closure rfl
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint] at h3
    exact (specializes_iff_mem_closure.mpr h3).antisymm h2 |>.eq

end MMP.IsWeaklySemistableWithReducedFibres
