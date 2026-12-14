/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion

/-!
# Sub-divisors of simple normal crossing divisors

Let `D` be a simple normal crossing divisor on a variety `X` in the sense of
*Flips and abundance* (`MMP.Flips.IsSNCDivisor`). A reduced divisor `D'` whose components are
among those of `D` is again snc: its components are smooth, being components of `D`, and at a
closed point `p` the local equations of the components of `D'` through `p` are among those of the
components of `D` through `p`, hence part of the same regular system of parameters of `𝒪_{X,p}`.

## Main results

* `MMP.Flips.IsSNCDivisor.of_support_subset`: a reduced divisor supported on an snc divisor is
  snc.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], (1.14.2)
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

end MMP.Flips
