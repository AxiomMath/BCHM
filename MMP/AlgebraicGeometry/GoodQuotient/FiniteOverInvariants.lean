module
public import Mathlib.RingTheory.Invariant.Basic
public import MMP.Attr

/-!
# Finiteness of a ring over its invariants under a finite group

Let `G` be a finite group acting on a finitely generated `R`-algebra `A` by `R`-algebra
automorphisms. Then `A` is a finite module over the invariant subalgebra `A^G`. Each `a : A` is
a root of the monic polynomial `∏ g, (X - g • a)` with coefficients in `A^G`, so `A` is integral
over `A^G`; and `A` is generated as an `A^G`-algebra by finitely many such elements.

## Main results

* `Module.Finite.fixedPoints_subalgebra`: `A` is a finite `FixedPoints.subalgebra R A G`-module.

## Implementation notes

For a finite group acting on an affine scheme `X = Spec A` of finite type over `ℂ`, an action
on `Spec A` is the same as an action on `A` by `ℂ`-algebra automorphisms, so the statement is
algebraic. The argument uses nothing about `ℂ`, and the statement holds over an arbitrary
commutative ring `R`.
-/

/-- A finitely generated `R`-algebra `A` with an action of a finite group `G` by `R`-algebra
automorphisms is a finite module over its invariant subalgebra `A^G`. -/
@[mmp "lem_tzn1_qt_finite_quotient_finite"]
public theorem Module.Finite.fixedPoints_subalgebra {R A G : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FiniteType R A] [Group G] [Finite G] [MulSemiringAction G A]
    [SMulCommClass G R A] :
    Module.Finite (FixedPoints.subalgebra R A G) A := by
  haveI := Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra R A G) A G
  haveI : Algebra.FiniteType (FixedPoints.subalgebra R A G) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (FixedPoints.subalgebra R A G) A
  exact Algebra.finite_iff_isIntegral_and_finiteType.2 ⟨inferInstance, inferInstance⟩
