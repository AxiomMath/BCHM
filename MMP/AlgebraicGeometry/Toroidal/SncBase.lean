module

public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Variety.QuasiProjective

/-!
# SNC bases

An *SNC base* is a pair `(B, D)` where `B` is a smooth quasi-projective variety and `D` is a
reduced simple normal crossing divisor on `B`, possibly `0`.

## Main definitions

* `IsSNCBase`: `(B, D)` is an SNC base, i.e. `IsSNCPair sB D` holds and `B` is quasi-projective
  over `k`.

## Implementation notes

In `IsSNCBase`, `B` is a scheme with structure morphism `sB : B ⟶ Spec k` over an arbitrary field
`k`; taking `k = ℂ` recovers complex varieties. The divisor `D = 0` is allowed, since `0` is snc on
every smooth variety. `IsSNCPair sB D` asserts that `B` is a smooth variety over `k` and that `D`
is snc on `B`; `IsSNCBase` extends it by `Mori.IsQuasiProjectiveVariety k sB`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- `(B, D)` is an *SNC base*: `B` is a smooth quasi-projective variety over `k` and `D` is a
reduced simple normal crossing divisor on `B` (possibly `0`). -/
@[mmp "def_tzn1_snc_base"]
public structure IsSNCBase {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (D : Mori.Divisor B) : Prop extends IsSNCPair sB D where
  /-- `B` is a quasi-projective variety over `k`. -/
  isQuasiProjectiveVariety : Mori.IsQuasiProjectiveVariety k sB

end MMP
