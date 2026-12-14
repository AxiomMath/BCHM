module

public import MMP.AlgebraicGeometry.Singularities.LocalGenerator

/-!
# Generic points of prime divisors and of their parametrisations

Let `X` be a scheme. A prime divisor `P` of `X` is an irreducible closed subset of codimension
one, the closure of its generic point `ξ_P`. This file records how `ξ_P` interacts with a
morphism `j : S ⟶ X` from an irreducible scheme whose image is `P`, and with the support of a
divisor on `X`.

* If `Set.range j = P` and `x` is the generic point of `S`, then `j x = ξ_P`: the image of `x`
  specialises to every point of `P`, in particular to `ξ_P`, and lies in `P = closure {ξ_P}`.
* `ξ_P` lies in the support of a divisor `D = ∑ d_E E` exactly when `d_P ≠ 0`, since `ξ_P` lies in
  a prime divisor `E` only when `E = P`.
* On an irreducible scheme the generic point of each irreducible component is the generic point
  of the whole space.

## Main results

* `MMP.Mori.isGenericPoint_componentGenericPoint_univ`: on an irreducible scheme, the generic
  point of an irreducible component is a generic point of the whole space.
* `MMP.Mori.PrimeDivisor.map_eq_genericPoint_of_range_eq`: a morphism whose image is the prime
  divisor `P` sends a generic point of its source to the generic point of `P`.
* `MMP.Mori.DivisorWithCoeffs.genericPoint_mem_supp_iff`,
  `MMP.Mori.DivisorWithCoeffs.genericPoint_notMem_supp`: the generic point of `P` lies in the
  support of `D` if and only if the coefficient of `D` along `P` is nonzero.
-/

@[expose] public section

universe u

open AlgebraicGeometry

namespace MMP.Mori

/-- On an irreducible scheme, the generic point of every irreducible component is a generic point
of the whole space. -/
theorem isGenericPoint_componentGenericPoint_univ (X : Scheme.{u}) [IrreducibleSpace X]
    (Z : irreducibleComponents X) :
    IsGenericPoint (componentGenericPoint X Z) (Set.univ : Set X) := by
  have hZ : (Z : Set X) = Set.univ :=
    Set.eq_univ_of_univ_subset (Z.2.2 (IrreducibleSpace.isIrreducible_univ X) (Set.subset_univ _))
  exact hZ ▸ isGenericPoint_componentGenericPoint X Z

namespace PrimeDivisor

/-- A morphism `j : S ⟶ X` whose image is the prime divisor `P` sends a generic point of `S` to
the generic point of `P`. -/
theorem map_eq_genericPoint_of_range_eq {X S : Scheme.{u}} {j : S ⟶ X} {P : PrimeDivisor X}
    (hP : Set.range j.base = (P.support : Set X)) {x : S}
    (hx : IsGenericPoint x (Set.univ : Set S)) : j x = P.genericPoint := by
  obtain ⟨s, hs⟩ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have h : j x ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h
  exact ((hs ▸ j.base.hom.map_specializes (hx.specializes (Set.mem_univ s))).antisymm h).eq

end PrimeDivisor

namespace DivisorWithCoeffs

variable {R : Type*} [Zero R] {X : Scheme.{u}}

/-- The generic point of a prime divisor `P` lies in the support of `D` if and only if the
coefficient of `D` along `P` is nonzero. -/
theorem genericPoint_mem_supp_iff {D : DivisorWithCoeffs R X} {P : PrimeDivisor X} :
    P.genericPoint ∈ D.supp ↔ D.coeff P ≠ 0 := by
  refine ⟨fun h => ?_, fun h => mem_supp_iff.2 ⟨P, h, ?_⟩⟩
  · obtain ⟨E, hE, hx⟩ := mem_supp_iff.1 h
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at hx
    rwa [Positivity.PrimeDivisor.eq_of_genericPoint_specializes hx] at hE
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl

/-- The generic point of a prime divisor `P` does not lie in the support of a divisor whose
coefficient along `P` vanishes. -/
theorem genericPoint_notMem_supp {D : DivisorWithCoeffs R X} {P : PrimeDivisor X}
    (h : D.coeff P = 0) : P.genericPoint ∉ D.supp :=
  fun hP => genericPoint_mem_supp_iff.1 hP h

end DivisorWithCoeffs

end MMP.Mori
