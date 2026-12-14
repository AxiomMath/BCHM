/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MMP.AlgebraicGeometry.Singularities.PairClasses

/-!
# Kawamata log terminal pairs are log canonical

A log variety `(X, D)` is Kawamata log terminal when every log discrepancy `a_ℓ(F, D)` of a
divisor `F` with nonempty center on `X` is `> 0`, and log canonical when every discrepancy
`a(F, D) = a_ℓ(F, D) - 1` is `≥ -1`. The first condition implies the second.

## Main results

* `MMP.Flips.IsKawamataLogTerminal.isLogCanonical`: a klt pair is log canonical.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- A Kawamata log terminal pair is log canonical: `a_ℓ(F, D) > 0` gives `a(F, D) ≥ -1`. -/
theorem IsKawamataLogTerminal.isLogCanonical {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {D : RDivisor X}
    (h : IsKawamataLogTerminal sX n K D) : IsLogCanonical sX n K D :=
  ⟨h.1, h.2.1, h.2.2.1, fun F hF a ha => by linarith [h.2.2.2 F hF _ ⟨a, ha, rfl⟩]⟩

end MMP.Flips
