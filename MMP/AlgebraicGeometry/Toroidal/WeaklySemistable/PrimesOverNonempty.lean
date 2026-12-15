module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOver
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.FibreComponentPrime

/-!
# Some prime divisor lies over every prime divisor

Let `h : V ⟶ T` be weakly semistable with reduced fibres with respect to a divisor `DT` of `T`,
and let `P` be a prime divisor of `T`. Then some prime divisor `Q` of `V` satisfies `h(Q) = P`,
that is, `Mori.PrimeDivisor.primesOver h P` is non-empty. Since `h` is surjective, the fibre of
`h` over the generic point of `P` is non-empty, and the closure in `V` of the generic point of any
of its irreducible components is a prime divisor lying over `P`.

## Main results

* `IsWeaklySemistableWithReducedFibres.primesOver_nonempty`: the set
  `Mori.PrimeDivisor.primesOver h P` is non-empty.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.IsWeaklySemistableWithReducedFibres

open MMP.Mori

/-- If `h : V ⟶ T` is weakly semistable with reduced fibres with respect to `DT`, then over every
prime divisor `P` of `T` lies some prime divisor `Q` of `V`, i.e. `h(Q) = P`. -/
@[mmp "lem_msp_primes_over_nonempty"]
public theorem primesOver_nonempty {k : Type u} [Field k] {V T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) (P : Mori.PrimeDivisor T) :
    (Mori.PrimeDivisor.primesOver h P).Nonempty := by
  obtain ⟨x, hx⟩ := hh.surjective.surj P.genericPoint
  obtain ⟨z0, -⟩ : x ∈ Set.range (h.fiberι P.genericPoint) := by
    rw [Scheme.Hom.range_fiberι]; exact hx
  have hirr : IsIrreducible (irreducibleComponent z0) := isIrreducible_irreducibleComponent
  have hz : closure {hirr.genericPoint} ∈ irreducibleComponents (h.fiber P.genericPoint) := by
    rw [hirr.isGenericPoint_genericPoint_closure.def, isClosed_irreducibleComponent.closure_eq]
    exact irreducibleComponent_mem_irreducibleComponents z0
  obtain ⟨Q, hQ, -⟩ := hh.exists_mem_primesOver_support_eq_closure P hz
  exact ⟨Q, hQ⟩

end MMP.IsWeaklySemistableWithReducedFibres

end
