module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra

/-!
# Semigroup algebras of submonoids of a lattice are domains

Let `R` be an integral domain, `M` a free abelian group (for instance a lattice) and `S ⊆ M` an
additive submonoid. The semigroup algebra $R[S]$, realised as `supportedSubalgebra R S`, is a
subring of the group algebra $R[M]$, which is `AddMonoidAlgebra R M`. Since `M` is free, it has
unique sums (`UniqueSums M`), so $R[M]$ is a domain, and hence so is $R[S]$.

## Main results

* `isDomain_supportedSubalgebra`: for a domain `R`, a free abelian group `M` and an additive
  submonoid `S ⊆ M`, the subalgebra $R[S]$ of $R[M]$ is a domain.

## Implementation notes

Cox, Little and Schenck treat coefficients in `ℂ` and a lattice of finite rank. Here `R` is an
arbitrary integral domain and `M` an arbitrary free `ℤ`-module, since finite rank is not
needed. A basis of `M` indexed by a type `ι` embeds `M` into `ι →₀ ℤ`, which has unique sums, so
$R[M]$ is a domain and so is its subring $R[S]$.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.1
-/

@[expose] public section

namespace MMP

/-- For an integral domain `R`, a free abelian group `M` (e.g. a lattice) and an additive
submonoid `S ⊆ M`, the semigroup algebra $R[S]$ is an integral domain. -/
@[mmp "lem_tsr_saturation_algebra_domain"]
public theorem isDomain_supportedSubalgebra {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module.Free ℤ M] (S : AddSubmonoid M) :
    IsDomain (supportedSubalgebra R S) := by
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  infer_instance

end MMP

end
