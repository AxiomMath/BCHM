module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# Prime divisors lying over a prime divisor

Let `V` and `T` be schemes and let `h : V ⟶ T` be a morphism of schemes. A prime divisor of a
scheme, an element of `PrimeDivisor`, is an integral closed subscheme of codimension one, and its
support is its underlying closed subset. A prime divisor `Q` of `V` lies over a prime divisor `P`
of `T` when the image under `h` of the support of `Q` equals the support of `P`, that is,
`h '' Q.support = P.support`.

## Main definitions

* `PrimeDivisor.primesOver`: for a morphism of schemes `h : V ⟶ T` and a prime divisor `P` of `T`,
  the set of prime divisors of `V` lying over `P`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

/-- The set of prime divisors `Q` of `V` with `h '' Q.support = P.support`, for a morphism of
schemes `h : V ⟶ T` and a prime divisor `P` of `T`. -/
@[mmp "def_msp_primes_over"]
public abbrev primesOver {V T : Scheme.{u}} (h : V ⟶ T) (P : PrimeDivisor T) :
    Set (PrimeDivisor V) :=
  {Q | h '' (Q.support : Set V) = P.support}

/-- A prime divisor `Q` of `V` lies over `P` iff the image of its support under `h` is the
support of `P`. -/
@[simp]
public theorem mem_primesOver_iff {V T : Scheme.{u}} {h : V ⟶ T} {P : PrimeDivisor T}
    {Q : PrimeDivisor V} : Q ∈ primesOver h P ↔ h '' (Q.support : Set V) = P.support :=
  Iff.rfl

end MMP.Mori.PrimeDivisor
