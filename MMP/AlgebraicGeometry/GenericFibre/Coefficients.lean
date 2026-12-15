module

public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# Divisor coefficients under restriction along a dominant morphism

Let `f : X ⟶ Y` be a dominant morphism from an irreducible Noetherian scheme, let `Q` be a prime
divisor of `X`, and let `P` be a prime divisor of `Y` whose generic point is the image under `f`
of the generic point of `Q`. Then for a divisor `D` on `Y`, the coefficient at `Q` of the
restriction `Mori.DivisorWithCoeffs.restrictAlong f D` equals the coefficient of `D` at `P`.

## Main results

* `Mori.DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq`: if
  `P.genericPoint = f Q.genericPoint`, then `(restrictAlong f D).coeff Q = D.coeff P`.

## Implementation notes

[BCHM] states this for the generic fibre of a dominant projective morphism `π : X ⟶ U` of normal
complex varieties, with `ℝ`-divisors. Since a prime divisor is determined by its generic point,
the statement here is for any prime divisor `P` of the target whose generic point is the image of
the generic point of `Q`; it needs neither the generic fibre, nor projectivity, nor the base
field, and holds for coefficients in any type with a zero. The generic fibre case takes
`f := π.fiberι η` for the generic point `η` of `U`, with `P` the prime divisor of `X`
corresponding to `Q` under `Mori.PrimeDivisor.exists_equiv_isHorizontal_fiber_genericPoint`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori.DivisorWithCoeffs

/-- Let `f : X ⟶ Y` be a dominant morphism from an irreducible Noetherian scheme, `Q` a prime
divisor of `X` and `P` a prime divisor of `Y` whose generic point is the image of the generic
point of `Q`. Then the coefficient of the restriction `restrictAlong f D` at `Q` is the
coefficient of `D` at `P`. -/
@[mmp "lem_bpr_generic_fibre_coefficients"]
public theorem coeff_restrictAlong_of_genericPoint_eq {R : Type*} [Zero R] {X Y : Scheme.{u}}
    [NoetherianSpace X] [IrreducibleSpace X] (f : X ⟶ Y) [IsDominant f]
    (D : DivisorWithCoeffs R Y) {Q : PrimeDivisor X} {P : PrimeDivisor Y}
    (hP : P.genericPoint = f Q.genericPoint) :
    (restrictAlong f D).coeff Q = D.coeff P := by
  have h : Order.coheight (f Q.genericPoint) = 1 := by
    rw [← hP]; exact PrimeDivisor.coheight_genericPoint P
  have hPe : PrimeDivisor.ofCoheightOne _ h = P := by
    apply PrimeDivisor.genericPoint_injective
    rw [PrimeDivisor.genericPoint_ofCoheightOne]
    exact hP.symm
  unfold restrictAlong
  simp only [DivisorWithCoeffs.coeff, Finsupp.ofSupportFinite_coe]
  rw [dif_pos h, hPe]

end MMP.Mori.DivisorWithCoeffs

end
